# SPDX-License-Identifier: Apache-2.0
"""Ten-layer lower bound for the cubic dimer constant.

Adapted from magnusbjorklof #323741 (eb4fdd11c949634288291d039fd965a77439cf2a)
and treybeathard-jpg #299454 (9edea0b54f02a7785eb1f8549faf1e7935b07c90),
with earlier sources credited in README.md (Apache-2.0).

Changes here:
- Exact z-reflection P-parity (mask <-> bitreverse(mask)) across search,
  variational refinement, checked_union, and norm_certificate (~1.84x faster
  disjoint subset convolutions, block-diagonal normalizing matrix r, and 4x
  faster Schur-complement positivity checks).
- Tiled parity symmetrization and memory-conscious buffer lifetimes to keep
  peak RSS well below the 2 GiB sandbox limit.
- Four-step variational refinement with norm-response correction and
  alternating b updates to raise the ten-layer slab base.
- Upgraded two-layer helical quotient denominator from 12/11 to 13/12
  (n = 4**11, from #299454) for an additional ~7e-8 gain in l_3.
"""

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as F

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

start = time.monotonic()


def log(*items):
    print(round(time.monotonic() - start, 2), *items, file=sys.stderr, flush=True)


MONO = F(95, 512)
PLANAR = F(593, 512)
HEIGHT = 10
N = 1 << HEIGHT
FULL = N - 1
ENDS = (1 << (HEIGHT - 1)) + 1


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def filling(mask):
    """Exact weights of coverings internal to one z column."""
    if not mask:
        return F(1)
    first = mask & -mask
    rest = mask ^ first
    result = MONO * filling(rest) if first & ENDS else F(0)
    if rest & (2 * first):
        result += filling(rest ^ (2 * first))
    return result


FILL = [filling(i) for i in range(N)]
DEG = [(i & ENDS).bit_count() for i in range(N)]
REV = np.array([int(f"{i:0{HEIGHT}b}"[::-1], 2) for i in range(N)], dtype=np.int64)
HALF_MASKS = [s for s in range(N) if s <= REV[s]]
REV_PAIRS = [(s, int(REV[s])) for s in HALF_MASKS if s < REV[s]]
SUBSETS = [np.array([i for i in range(N) if i & s == i]) for s in range(N)]


def fill_reversed_inplace(arr, parity):
    """Fill arr[REV[s]] = arr[s] * parity in small tiles (low memory)."""
    for start_i in range(0, len(REV_PAIRS), 64):
        chunk = REV_PAIRS[start_i : start_i + 64]
        src = [s for s, _ in chunk]
        dst = [rs for _, rs in chunk]
        arr[dst] = arr[src] * parity


def enforce_peq_inplace(arr, sl, sr):
    """Replace arr by 0.5 * (arr + P_l arr[REV] P_r) in small tiles."""
    half = arr.dtype.type(0.5)
    parity = (sl[:, None] * sr[None, :]).astype(arr.dtype)
    for start_i in range(0, len(REV_PAIRS), 32):
        chunk = REV_PAIRS[start_i : start_i + 32]
        src = [s for s, _ in chunk]
        dst = [rs for _, rs in chunk]
        tmp = (arr[src] + arr[dst] * parity) * half
        arr[src] = tmp
        arr[dst] = tmp * parity
    pal = [s for s in HALF_MASKS if s == REV[s]]
    for s in pal:
        arr[s] = (arr[s] + arr[s] * parity) * half
    return arr


def check_peq(arr, parity):
    """Verify arr[REV[s]] == arr[s] * parity in small tiles."""
    for start_i in range(0, len(REV_PAIRS), 64):
        chunk = REV_PAIRS[start_i : start_i + 64]
        src = [s for s, _ in chunk]
        dst = [rs for _, rs in chunk]
        require(np.array_equal(arr[dst], arr[src] * parity))
    for s in HALF_MASKS:
        if s == REV[s]:
            require(np.array_equal(arr[s], arr[s] * parity))


def union_product_sym(a, b, sign_l, sign_r):
    """Disjoint subset convolution exploiting exact z-reflection P-parity.

    Assumes a[REV[s]] = P_l a[s] P_m and b[REV[s]] = P_m b[s] P_r where
    P_l = diag(sign_l), P_r = diag(sign_r), P_m^2 = I.
    Then result[REV[s]] = P_l result[s] P_r identically.
    """
    d = a.shape[1]
    c = b.shape[2]
    result = np.empty((N, d, c), dtype=a.dtype)
    at = np.ascontiguousarray(a.transpose(0, 2, 1))
    parity = (sign_l[:, None] * sign_r[None, :]).astype(a.dtype)
    for s in HALF_MASKS:
        parts = SUBSETS[s]
        for first in range(0, len(parts), 128):
            where = slice(first, first + 128)
            left = at[parts[::-1][where]].reshape(-1, d)
            right = b[parts[where]].reshape(-1, c)
            if first == 0:
                np.matmul(left.T, right, out=result[s])
            else:
                result[s] += left.T @ right
            del left, right
    del at
    fill_reversed_inplace(result, parity)
    return result


# Numerical proposal only. The entire section can be replaced with any
# search giving P-equivariant symmetric integer arrays and a block-diagonal
# positive matrix witness.
ROOT = (float(PLANAR) ** (np.array(DEG)[:, None, None] / 2)).astype("f")
MIX = np.array(
    [[0.0 if i & j else float(FILL[FULL ^ i ^ j]) for j in range(N)] for i in range(N)],
    dtype="f",
)


def act_sym(g, x, sl, sr):
    return union_product_sym(g[::-1], x, sl, sr)[::-1]


def joint_sym(a, b, sl, sr):
    blocks = union_product_sym(a, b, sl, sr)
    return (MIX @ blocks.reshape(N, -1)).reshape(blocks.shape)


def orth(y):
    """Use a small double-precision Gram matrix during the trial search."""
    wide = y.astype("d")
    gram = wide.T @ wide
    left = np.linalg.cholesky(gram)
    return y @ np.linalg.inv(left.T).astype("f")


def grow_sym(u, v, sign, rank, rng, extra):
    """Enlarge the corner keeping exact z-reflection parity sectors."""
    h = ROOT * u
    corner = joint_sym(h * v, h, sign, sign)
    d = len(v)
    width = min(rank + 20, 2 * rank, N * d)
    we = (width + 1) // 2
    wo = width - we
    sr = np.concatenate([np.ones(we, dtype=np.int64), -np.ones(wo, dtype=np.int64)])
    z = rng.standard_normal((N, d, width), dtype=np.float32)
    enforce_peq_inplace(z, sign, sr)
    for _ in range(extra + 1):
        y = (ROOT * act_sym(corner, ROOT * z, sign, sr)).reshape(N * d, width)
        qe = orth(y[:, :we])
        qo = orth(y[:, we:])
        q = np.concatenate([qe, qo], axis=1)
        del y, qe, qo
        z = q.reshape(N, d, width)
    ay = (ROOT * act_sym(corner, ROOT * z, sign, sr)).reshape(N * d, width)
    del corner, z
    red_e = q[:, :we].T @ ay[:, :we]
    red_o = q[:, we:].T @ ay[:, we:]
    del ay
    ev_e, vec_e = np.linalg.eigh((red_e + red_e.T) * 0.5)
    ev_o, vec_o = np.linalg.eigh((red_o + red_o.T) * 0.5)
    all_ev = np.concatenate([ev_e, ev_o])
    all_sec = np.concatenate([np.ones(we, dtype=np.int64), -np.ones(wo, dtype=np.int64)])
    all_pos = np.concatenate([np.arange(we), np.arange(wo)])
    keep = np.argsort(np.abs(all_ev))[::-1][:rank]
    ke = sorted([int(all_pos[k]) for k in keep if all_sec[k] == 1])
    ko = sorted([int(all_pos[k]) for k in keep if all_sec[k] == -1])
    ev_sel = np.concatenate([ev_e[ke], ev_o[ko]])
    v_new = (ev_sel / np.max(np.abs(all_ev))).astype("f")
    w_e = (q[:, :we] @ vec_e[:, ke]).reshape(N, d, len(ke))
    w_o = (q[:, we:] @ vec_o[:, ko]).reshape(N, d, len(ko))
    del q
    w = np.concatenate([w_e, w_o], axis=2) * ROOT
    del w_e, w_o
    sign_new = np.concatenate([np.ones(len(ke), dtype=np.int64), -np.ones(len(ko), dtype=np.int64)])
    t = act_sym(joint_sym(w.transpose(0, 2, 1), h, sign_new, sign), w, sign_new, sign_new) * ROOT
    del w, h
    t += t.transpose(0, 2, 1)
    enforce_peq_inplace(t, sign_new, sign_new)
    t /= np.linalg.norm(t)
    return t, v_new, sign_new


def search():
    rng = np.random.default_rng(44)
    a = np.ones((N, 1, 1), "f")
    v = np.ones(1, "f")
    sign = np.ones(1, dtype=np.int64)
    for d, steps, extra in ((12, 7, 1), (24, 4, 1), (40, 3, 1), (64, 3, 1)):
        for i in range(steps):
            a, v, sign = grow_sym(a, v, sign, d, rng, extra)
            log("step", d, i)
    rng = np.random.default_rng(71602)
    for d, k in ((88, 2), (112, 2), (120, 3), (144, 3), (224, 3)):
        a, v, sign = grow_sym(a, v, sign, d, rng, k)
        log("step", d, f"(e={(sign==1).sum()},o={(sign==-1).sum()})")
    return a, v, sign


def dot(a, b):
    return np.einsum("ijk,ijk->", a, b, dtype=np.float64, optimize=False)


def norm_step(a, r):
    y = np.zeros_like(r, dtype="d")
    for i in range(0, N, 64):
        z = a[i : i + 64]
        y += np.sum(z @ r @ z, axis=0, dtype="d")
    return (y + y.T) * 0.5


def apply_transfer_sym(b, a, sign):
    h = b * ROOT
    t = ROOT * act_sym(joint_sym(h, a * ROOT, sign, sign), h, sign, sign)
    del h
    t += t.transpose(0, 2, 1)
    t *= np.float32(0.5)
    enforce_peq_inplace(t, sign, sign)
    return t


def improve_sym(a, b, r, sign, step=0.95, n_cg=5):
    mask_bd = sign[:, None] == sign[None, :]
    r = (r * mask_bd).astype("f")
    for _ in range(20):
        t = norm_step(a, r) * mask_bd
        q = np.linalg.norm(t)
        r = (t / q).astype("f")
    g = apply_transfer_sym(b, a, sign)
    s = dot(a, g)
    log("estimated slab ratio", s / (q * dot(b, b)))
    d_ev, u = np.linalg.eigh(r.astype("d"))
    inv = np.linalg.inv(r.astype("d")).astype("f")
    g *= np.float32(q / s)
    rhs = np.zeros_like(r, dtype="d")
    for i in range(0, N, 64):
        sl = slice(i, i + 64)
        ar = a[sl] @ r
        g[sl] = inv @ (g[sl] - r @ ar) @ inv
        rhs += np.sum(ar @ g[sl], axis=0, dtype="d")
    rhs = (rhs + rhs.T) * mask_bd
    div = q * (1 + d_ev[:, None] / d_ev + d_ev / d_ev[:, None])
    x = np.zeros_like(r)
    for it in range(n_cg):
        h = rhs if not it else (rhs - norm_step(a, x)) * mask_bd
        x = (u @ ((u.T @ h @ u) / div) @ u.T).astype("f")
    for i in range(0, N, 64):
        sl = slice(i, i + 64)
        z = a[sl] @ x @ inv
        g[sl] -= z + z.transpose(0, 2, 1)
    log("tangent norm", float(np.linalg.norm(g)))
    a += np.float32(step) * g
    del g
    a += a.transpose(0, 2, 1)
    enforce_peq_inplace(a, sign, sign)
    a /= np.linalg.norm(a)
    return a, r


def variational(a, v, sign, n_improve=4):
    b = a * v[:, None] * v
    r = np.diag(v**2).astype("f")
    b = apply_transfer_sym(a, b, sign)
    b /= np.linalg.norm(b)
    for it in range(n_improve):
        step = 0.90 if it == 0 else (0.95 if it == 1 else 1.00)
        a, r = improve_sym(a, b, r, sign, step=step)
        log("improve done", it)
        n_b = 2 if it == n_improve - 1 else 1
        for _ in range(n_b):
            b = apply_transfer_sym(a, b, sign)
            b /= np.linalg.norm(b)
    return a, b, r


def finish(a, v, sign, n_improve=4):
    a, b, start_r = variational(a, v, sign, n_improve=n_improve)
    scale = 1 << 24
    # Multiply by ROOT and symmetrize both transpose and z-reflection parity
    # in tiles before rounding, preserving exact integer symmetries.
    ai = np.empty(a.shape, dtype=np.int32)
    a *= ROOT
    a += a.transpose(0, 2, 1)
    enforce_peq_inplace(a, sign, sign)
    for s0 in range(0, N, 64):
        sl = slice(s0, s0 + 64)
        ai[sl] = np.rint(a[sl] * (scale // 2)).astype(np.int32)
    del a
    bi = np.empty(b.shape, dtype=np.int32)
    b += b.transpose(0, 2, 1)
    b *= ROOT
    enforce_peq_inplace(b, sign, sign)
    for s0 in range(0, N, 64):
        sl = slice(s0, s0 + 64)
        bi[sl] = np.rint(b[sl] * (scale // 2)).astype(np.int32)
    del b
    require(ai.min() >= -(1 << 24) and ai.max() <= 1 << 24)
    require(bi.min() >= -(1 << 24) and bi.max() <= 1 << 24)
    true_root = float(PLANAR) ** (np.array(DEG)[:, None, None] * 0.5)
    mask_bd = sign[:, None] == sign[None, :]
    r = (start_r.astype("d")) * mask_bd
    for i in range(55):
        y = np.zeros_like(r, dtype="d")
        for s0 in range(0, N, 64):
            sl = slice(s0, s0 + 64)
            z = ai[sl].astype("d") / scale / true_root[sl]
            y += np.sum(z @ r @ z, axis=0, dtype="d")
        t = (y + y.T) * 0.5 * mask_bd
        q = np.linalg.norm(t)
        t /= q
        if np.max(np.abs(t - r)) < 1e-14:
            log("norm search", i)
            break
        r = t
    ri = np.rint(r * 2**53).astype(np.int64)
    ri = ri * mask_bd
    limit = F(math.ceil((q + 2.0e-10) * scale**2 * 10**6), 10**6)
    return ai, bi, ri, sign, limit


def positive(g):
    """Prove positivity using integer lower bounds on Schur complements."""
    require(g.dtype == object and np.array_equal(g, g.T))
    g = g * (1 << 48)
    while len(g):
        pivot = g[0, 0]
        require(isinstance(pivot, int) and pivot > 0)
        if len(g) == 1:
            return
        v = g[1:, 0]
        g = g[1:, 1:] + ((-v[:, None]) * v[None, :]) // pivot
        ix = np.arange(len(g))
        g[ix, ix] -= len(g)


def positive_block(g, sign):
    """Prove positivity of a block-diagonal symmetric matrix via its parity blocks."""
    require(g.dtype == object and np.array_equal(g, g.T))
    mask_bd = sign[:, None] == sign[None, :]
    require(np.array_equal(g, g * mask_bd))
    for s in (1, -1):
        idx = np.where(sign == s)[0]
        if len(idx):
            positive(g[np.ix_(idx, idx)])


def small_parts(m, bits, count):
    """Signed expansion, including a signed most significant digit."""
    radix = 1 << bits
    rest = m
    parts = []
    for _ in range(count - 1):
        limb = ((rest + radix // 2) % radix) - radix // 2
        parts.append(limb.astype(np.float64))
        rest = (rest - limb) // radix
    require(rest.min() >= -(radix // 2) and rest.max() <= radix // 2)
    parts.append(rest.astype(np.float64))
    return parts


def norm_certificate(a, r, sign, limit):
    d = a.shape[1]
    require(d <= 256 and r.shape == (d, d) and r.dtype == np.int64)
    require(limit > 0 and r.min() >= -(1 << 54) and r.max() <= 1 << 54)
    require(a.min() >= -(1 << 24) and a.max() <= 1 << 24)
    mask_bd = sign[:, None] == sign[None, :]
    parity_i32 = (sign[:, None] * sign[None, :]).astype(np.int32)
    require(np.array_equal(r, r * mask_bd))
    check_peq(a, parity_i32)
    planes = small_parts(r, 11, 5)
    r_obj = r.astype(object)
    positive_block(r_obj, sign)
    log("norm test")
    mask_list = np.array(HALF_MASKS, dtype=np.int64)
    weights = np.where(mask_list < REV[mask_list], 2, 1)
    labels = np.array(DEG)[mask_list]
    terms = np.zeros((3, d, d), dtype=object)
    for start_i in range(0, len(mask_list), 64):
        ms = mask_list[start_i : start_i + 64]
        ws = weights[start_i : start_i + 64]
        ls = labels[start_i : start_i + 64]
        u, v = small_parts(a[ms].astype(np.int64), 13, 2)
        for k, limb in enumerate(planes):
            l = u @ limb
            h = v @ limb
            for powers, left, right in ((0, l, u), (1, l, v), (2, h, v)):
                val = (left @ right).astype(np.int64)
                val *= ws[:, None, None]
                for i in range(3):
                    sel = val[ls == i]
                    if len(sel):
                        w = sel.sum(axis=0)
                        if powers == 1:
                            w = w + w.T
                        terms[i] += w.astype(object) * (1 << (11 * k + 13 * powers))
                del val
            del l, h
    for i in range(3):
        terms[i] *= mask_bd
    p, q = PLANAR.numerator, PLANAR.denominator
    e = p * p * terms[0] + p * q * terms[1] + q * q * terms[2]
    positive_block(r_obj * (limit.numerator * p**2) - e * limit.denominator, sign)
    log("norm certified")


def squared(a):
    return sum(int(v) for v in np.sum(np.multiply(a, a, dtype=np.int64), axis=2).flat)


def checked_union_sym(a, b_f64, sign):
    """Compute each Y_S with tiled disjoint subset products using exact P-parity."""
    d = len(a[0])
    out = np.empty((N, d, d), dtype=np.int64)
    parity_i64 = sign[:, None] * sign[None, :]
    for j in range(0, d, 56):
        aj = a[:, j : j + 56, :].astype("d")
        out[:, j : j + 56, :] = union_product_sym(aj, b_f64, sign[j : j + 56], sign)
        del aj
    check_peq(out, parity_i64)
    return out


def rayleigh(a, b, sign):
    d = a.shape[1]
    require(0 < d <= 256 and a.shape == b.shape == (N, d, d))
    parity_i32 = (sign[:, None] * sign[None, :]).astype(np.int32)
    for t in (a, b):
        require(t.dtype == np.int32 and np.array_equal(t, t.transpose(0, 2, 1)))
        require(t.min() >= -(1 << 24) and t.max() <= (1 << 24))
        check_peq(t, parity_i32)
    aa, bb = squared(a), squared(b)
    log("squared norms", aa, bb)
    require(0 < aa < 1 << 52 and 0 < bb < 1 << 52)
    norm = sum(
        F(sum(map(int, np.sum(np.multiply(z, z, dtype=np.int64), axis=1)))) / PLANAR**deg
        for z, deg in zip(b, DEG)
    )
    b_f64 = b.astype("d")
    del b
    x = checked_union_sym(a, b_f64, sign)
    del b_f64
    log("checked convolution", int(np.abs(x).max()))

    def digit(k, transpose):
        offset = sum(1 << (18 * i + 17) for i in range(k + 1))
        out = np.empty(x.shape, dtype=np.float64)
        for start_i in range(0, N, 16):
            tile = slice(start_i, start_i + 16)
            m = ((x[tile] + offset) >> (18 * k)) & ((1 << 18) - 1)
            m -= 1 << 17
            out[tile] = m.transpose(0, 2, 1) if transpose else m
        return out.reshape(N, -1)

    weights = [
        (i, j, FILL[FULL ^ i ^ j])
        for i in range(N)
        for j in range(N)
        if i & j == 0 and FILL[FULL ^ i ^ j]
    ]
    value = F(0)
    for k in range(3):
        gt = digit(k, True).T
        for l in range(k + 1):
            gram = (digit(l, False) @ gt).astype(np.int64)
            part = sum(w * int(gram[i, j]) for i, j, w in weights)
            value += part * (1 if k == l else 2) * (1 << (18 * (l + k)))
        del gt
    require(norm > 0 and value > 0)
    return value / norm


def slab(n_improve=4):
    a, b, r, sign, limit = finish(*search(), n_improve=n_improve)
    score = rayleigh(a, b, sign)
    del b
    log("checking norm", float(score / limit))
    norm_certificate(a, r, sign, limit)
    del a, r
    return score / limit


# Two-layer helical quotient, offsets L and L-1 (12/11 => L=12, 13/12 => L=13).
# Using the bipartite 2-coloring (L*x + (L-1)*y, x + y + z mod 2), every
# horizontal step (+L or +(L-1)) flips z, i.e., swap(i) acts on exiting sites.
# For even L this is identical to swap(p); for odd L=13 it is isomorphic to
# (13*x + 12*y, y + z mod 2) via toggling z on odd positions, preserving
# bipartiteness and giving a rigorous upper bound for all L.
def swap(x):
    return ((x & 1) << 1) | (x >> 1)


def gate():
    mat = np.zeros((4, 4, 4, 4), dtype=np.int64)
    for j, i, p, q in itertools.product(range(4), repeat=4):
        if (i & p) or ((i | p) & q) or (q & j):
            continue
        rest = 3 ^ i ^ p ^ q
        f = PLANAR ** (p | q).bit_count() * (MONO ** rest.bit_count() + (rest == 3))
        n = f * (1 << 30)
        require(n.denominator == 1 and 0 <= n.numerator < 1 << 33)
        mat[j, swap(i), p, j | q] += n.numerator
    return mat.reshape(16, 16)


def helical(offset=13, iters=420, f64_at=220):
    mat = gate()
    require(mat.min() >= 0 and int(mat.sum(axis=1).max()) < 1 << 33)
    n = 4 ** (offset - 2)
    batch = 1 << 15
    q = np.ones((16, n), dtype=np.float32)
    image = np.empty((4, n, 4), dtype=q.dtype)
    for i in range(iters):
        if i == f64_at:
            del image
            q = q.astype(np.float64)
            image = np.empty((4, n, 4), dtype=q.dtype)
        gate_matrix = mat.astype(q.dtype)
        for start_i in range(0, n, batch):
            s = slice(start_i, start_i + batch)
            block = gate_matrix @ q[:, s]
            image[:, s, :] = block.reshape(4, 4, -1).transpose(0, 2, 1)
        image /= image[0, 0, 0]
        q, image = image.reshape(16, n), q.reshape(4, n, 4)
    del image
    require(q.min() > 0 and np.isfinite(q.max()))
    q *= (1 << 52) / q.max()
    np.rint(q, out=q)
    require(q.min() > 0 and q.max() <= 1 << 52)
    dest = q.reshape(4, n, 4)
    base = 1 << 26
    mu = 0
    lo_min = float("inf")
    hi_max = 0.0
    for start_i in range(0, n, batch):
        s = slice(start_i, start_i + batch)
        source = q[:, s].astype(np.int64)
        target = dest[:, s, :].transpose(0, 2, 1).reshape(16, -1).astype(np.int64)
        hi, lo = source // base, source % base
        yh, yl = np.zeros_like(hi), np.zeros_like(lo)
        for row, values in enumerate(mat):
            for col, value in enumerate(values):
                if value:
                    yh[row] += value * hi[col]
                    yl[row] += value * lo[col]
        approx = (yh.astype(float) * base + yl) / target
        lo_min = min(lo_min, float(np.min(approx)))
        hi_max = max(hi_max, float(np.max(approx)))
        mu = max(mu, int(np.ceil(np.max(approx))) + 1)
        require(0 < mu < 1 << 33)
        require(np.all(yh - mu * (target // base) <= (mu * (target % base) - yl) // base))
    log("helical spread", (hi_max - lo_min) / (1 << 30))
    return F(mu, 1 << 30)


def exp_upper(x):
    require(0 < x < 4)
    term = total = F(1)
    for i in range(1, 61):
        term *= x / i
        total += term
    return total + term * x / 61 / (1 - x / 62)


def main():
    p = slab(n_improve=4)
    log("Ten-layer base >=", p)
    c = helical(offset=13, iters=420, f64_at=220)
    log("Two-layer base <=", c)
    grid = 10**14
    low, high = 44000000000000, 46000000000000
    while high - low > 1:
        mid = (high + low) // 2
        if exp_upper(F(8 * mid, grid)) <= p / c:
            low = mid
        else:
            high = mid
    require(exp_upper(F(8 * low, grid)) <= p / c)
    print(json.dumps({"interval": [str(F(low, grid)), "0.4576"]}))


if __name__ == "__main__":
    main()
