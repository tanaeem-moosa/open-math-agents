"""Rigorous enclosure of the topological entropy h of the Henon map H(x,y) = (1 + y - 7/5 x^2, 3/10 x) on its set K of
bounded orbits. The last line printed is {"interval": [lower, upper]}; this program proves both ends. README.md has the proofs:
its part U and part L correspond to the two parts below, which share no code. main() at the end runs part L, then part U.

Part U, upper bound h <= u (README part U, sections U1-U6)
  1. h <= limsup (1/n) log #Fix(H^n)                                   (Katok's horseshoe theorem for surfaces; U1)
  2. Code orbits x_{k+1} = 1 - a x_k^2 + b x_{k-1} by three cells L, C, R; list every word of length m that interval
     arithmetic cannot exclude. These words are the states of a finite graph; every periodic orbit is a closed path (U2).
  2b. Near the fold, split each state by the longer words (windows) around it, enclose x_now again for every window, cutting
     it into pieces that are contracted separately, and drop the windows that no orbit has. Every periodic orbit still follows
     a closed path of the new graph (U5).
  3. Multiplicity lemma: mark some states critical. If the inequalities checked in verify() hold, at most
     2^(number of critical states on the path) real periodic orbits follow one and the same closed path (U3, U4).
  4. Hence h <= log rho(A), A = adjacency matrix of the new graph with weight 2 on critical states; rho(A) is bounded with
     an integer vector x > 0 and A x <= lambda x (Collatz-Wielandt).
  Rounding: IEEE double precision with outward padding (up(), inv(), PAD; U6), exact integers in step 4, an mpmath interval for
  the logarithm. The search for slopes, radii, critical states and the centres of step 2b needs no rigour: verify() checks the
  values found.

Part L, lower bound h >= l (README part L, sections L1-L4), in lower_bound()
  Covering relations of h-sets (Zgliczynski-Gidea) along the shift of a symbolic coding by a partition curve. Every closed walk
  of verified coverings gives a periodic point, and points of different walks are separated because every h-set lies strictly
  on the side of the curve given by its symbol; so h >= log rho(A) for the 0-1 matrix of verified coverings. The h-sets are
  not stored: Part 2 of lower_bound() rebuilds them by a deterministic non-rigorous search, and Part 3 verifies whatever Part 2
  built, with interval arithmetic (np.nextafter after every operation), exact integers and an mpmath interval for the logarithm.

Adapted by magnusbjorklof under Apache-2.0 from detochenko #314132
at 78c1b61e9ff6461e9badff3855b653d2fc48e825, based on the methods and proof
of vladimir23904-afk #307077 (004b8da9) and the earlier cells of detochenko.
New in part U: project orbit tails to a quadratic, intersect overlapping
word boxes, keep longer contexts near the fold, and refine extreme pieces.
Part L is the prior covering proof and program.
"""
import json
import sys
import time
from fractions import Fraction

import numpy as np
from mpmath import iv, mp

a, b = 1.4, 0.3                       # rounded; the exact 7/5 and 3/10 differ by less than 2e-16
M = 10 / 7 + 1e-12                    # |x| <= 10/7 on K
PAD = 1e-12
PAST, FUTURE = 4, 16                  # a state is a word of PAST + 1 + FUTURE symbols; "now" is position PAST
CELLS = ((0.0105, 0.035), (0.0, 0.035), (-0.095, 0.04))   # (centre, half-width) of the cell C after L, C, R
J, DEPTH, TOL = 4, 22, 0.0000005     # refinement near the fold: radius, bisection depth, piece width
NEAR = (-0.18, 0.12)                  # centres of the refinement: states whose interval meets this range
WBLOCK = 12000                         # rows per call of window_box() in refine(); rows are independent, so this only bounds memory
BLOCK = 8192                          # source words per block in extend(); rows are independent, so this only bounds memory
T0 = time.time()


def log(*args):
    print("[%6.1f s]" % (time.time() - T0), *args, flush=True)


def up(x):
    """an upper bound for a non-negative quantity whose computed value is x"""
    return x * (1 + 1e-9) + 1e-13


def inv(lo, hi):
    """(l, h, ok): where ok, 1/y lies in [l, h] for all real y in [lo, hi] (lo, hi known up to 1e-13); ok is False where the
    interval comes closer than 1e-4 to zero. For a complex disc with real diameter [lo, hi], 1/disc is then the disc with real
    diameter [l, h]."""
    lo, hi = lo - PAD, hi + PAD
    ok = (lo > 1e-4) | (hi < -1e-4)
    return 1 / np.where(ok, hi, 1.0), 1 / np.where(ok, lo, 1.0), ok


def dist(l, h, mu):
    """upper bound of |z - mu| for z in [l, h], or in the disc with real diameter [l, h]"""
    return up(np.maximum(np.abs(l - mu), np.abs(h - mu)))


# ---------------------------------------------------------------------------------------------------------------------
# Step 2: words and interval enclosures. W[i] is a word (0,1,2 = L,C,R); the orbit points x_j, j = 0..n-1, of every orbit
# with this word satisfy lo[i,j] <= x_j <= hi[i,j].

CELL = np.zeros((4, 3, 2))            # CELL[previous symbol][symbol]; previous symbol 3 = unknown (hull of the three cases)
for _p in range(3):
    _c, _d = CELLS[_p]
    CELL[_p] = [(-M, _c - _d), (_c - _d, _c + _d), (_c + _d, M)]
CELL[3, :, 0], CELL[3, :, 1] = CELL[:3, :, 0].min(0), CELL[:3, :, 1].max(0)


def propagate(W, lo, hi, sweeps):
    """interval constraint propagation with x_i^2 = (1 + b x_{i-1} - x_{i+1})/a and x_i = 1 - a x_{i-1}^2 + b x_{i-2}"""
    n = lo.shape[1]
    lo, hi = np.asfortranarray(lo), np.asfortranarray(hi)                     # column-major copies: same arithmetic, faster
    for _ in range(sweeps):
        alive = np.ones(len(lo), bool)
        for i in list(range(n)) + list(range(n - 2, -1, -1)):
            pl, ph = (lo[:, i - 1], hi[:, i - 1]) if i > 0 else (-M, M)
            nl, nh = (lo[:, i + 1], hi[:, i + 1]) if i < n - 1 else (-M, M)
            q0 = (1 + b * pl - nh) / a - PAD                                  # q0 <= x_i^2 <= q1
            q1 = (1 + b * ph - nl) / a + PAD
            alive &= q1 >= 0
            big, small = np.sqrt(np.maximum(q1, 0)) + PAD, np.maximum(np.sqrt(np.maximum(q0, 0)) - PAD, 0)
            l, h = np.maximum(lo[:, i], -big), np.minimum(hi[:, i], big)
            l, h = np.where(l > -small, np.maximum(l, small), l), np.where(h < small, np.minimum(h, -small), h)
            if i > 0:
                ppl, pph = (lo[:, i - 2], hi[:, i - 2]) if i > 1 else (-M, M)
                s1 = np.maximum(pl * pl, ph * ph)
                s0 = np.where((pl <= 0) & (ph >= 0), 0, np.minimum(pl * pl, ph * ph))
                l, h = np.maximum(l, 1 - a * s1 + b * ppl - PAD), np.minimum(h, 1 - a * s0 + b * pph + PAD)
            alive &= l <= h
            lo[:, i], hi[:, i] = l, h
        W, lo, hi = W[alive], lo[alive], hi[alive]
    return W, lo, hi


def eliminate(W, lo, hi, rounds=2, sweeps=4):
    """README section 3 (lemma 1) applied to V = x - c, c an approximate orbit with residual e: |V_k| <= v_k. Rows = positions."""
    n = lo.shape[1]
    if n < 4:
        return W, lo, hi
    L, H = lo.T.copy(), hi.T.copy()
    alive = np.ones(L.shape[1], bool)
    for _ in range(rounds):
        c = (L + H) / 2                                                       # centre: Newton steps, no rigour needed
        for _ in range(4):
            d, y, x = np.ones_like(c), np.zeros_like(c), np.zeros_like(c)
            r = 1 - a * c[1:-1] ** 2 + b * c[:-2] - c[2:]
            for k in range(1, n - 1):
                d[k] = 2 * a * c[k] + (b / d[k - 1] if k > 1 else 0)
                d[k] = np.where(np.abs(d[k]) < 0.02, 0.02, d[k])
                y[k] = r[k - 1] + (b * y[k - 1] / d[k - 1] if k > 1 else 0)
            for k in range(n - 2, 0, -1):
                x[k] = (y[k] - x[k + 1]) / d[k]
            c = np.clip(c + np.clip(x, -0.1, 0.1), L, H)
        e = np.zeros_like(c)
        e[1:-1] = up(np.abs(1 - a * c[1:-1] ** 2 + b * c[:-2] - c[2:]))       # |residual|
        v = up(np.maximum(H - c, c - L))
        A0, A1 = a * (L + c), a * (H + c)                                     # range of 2a mid_k, mid_k = (x_k + c_k)/2
        mu, s = np.zeros_like(c), np.zeros_like(c)                            # slopes: any values are allowed
        G, R = [None] * n, [None] * n
        for k in range(n - 2, 0, -1):
            G[k] = l, h, ok = inv(A0[k] + mu[k], A1[k] + mu[k])
            mu[k - 1] = np.where(ok & (np.maximum(np.abs(l), np.abs(h)) * b < 0.35), b * (l + h) / 2, 0)
        for k in range(1, n - 1):
            R[k] = l, h, ok = inv(A0[k] - b * s[k], A1[k] - b * s[k])
            s[k + 1] = np.where(ok & (np.maximum(np.abs(l), np.abs(h)) < 1.2), -(l + h) / 2, 0)
        tau, sig = np.zeros_like(c), np.zeros_like(c)
        tau[:-1] = up(v[1:] + np.abs(mu[:-1]) * v[:-1])
        sig[1:] = up(v[:-1] + np.abs(s[1:]) * v[1:])
        d0, d1 = A0 + mu - b * s - PAD, A1 + mu - b * s + PAD
        dm = np.maximum(d0, -d1)                                              # |2a mid + mu - b s| >= dm
        for _ in range(sweeps):
            for k in range(n - 3, 0, -1):
                l, h, ok = G[k + 1]
                t = up(dist(b * l, b * h, mu[k]) * v[k] + (tau[k + 1] + e[k + 1]) * dist(l, h, 0))
                tau[k] = np.minimum(tau[k], np.where(ok, t, np.inf))
            for k in range(2, n - 1):
                l, h, ok = R[k - 1]
                t = up(dist(-h, -l, s[k]) * v[k] + (b * sig[k - 1] + e[k - 1]) * dist(l, h, 0))
                sig[k] = np.minimum(sig[k], np.where(ok, t, np.inf))
            for k in range(1, n - 1):
                ok = dm[k] > 1e-4
                t = up((tau[k] + b * sig[k] + e[k]) / np.where(ok, dm[k], 1))
                v[k] = np.minimum(v[k], np.where(ok, t, np.inf))
        L, H = np.maximum(L, c - v - PAD), np.minimum(H, c + v + PAD)
        bad = (L > H).any(0)                                                  # no orbit has this word
        alive &= ~bad
        L, H = np.where(bad, 0, L), np.where(bad, 1, H)
    return W[alive], L.T[alive].copy(), H.T[alive].copy()


def bisect(W, lo, hi, tol=0.06, rounds=3, parts=4):
    """cut the widest interval of a word into parts, contract each part, and take the hull of what is left"""
    n = lo.shape[1]
    if n < 7:
        return W, lo, hi
    for _ in range(rounds):
        width = (hi - lo)[:, 1:(n - 4 if n > 8 else n - 2)]
        rows = np.flatnonzero(width.max(1) > tol)
        if len(rows) == 0:
            break
        tag, col, f = np.repeat(rows, parts), np.repeat(width[rows].argmax(1) + 1, parts), np.tile(np.arange(parts), len(rows))
        l, h, r = lo[tag].copy(), hi[tag].copy(), np.arange(len(tag))
        l0, h0 = l[r, col].copy(), h[r, col].copy()
        l[r, col] = np.where(f == 0, l0, l0 + f * ((h0 - l0) / parts))
        h[r, col] = np.where(f == parts - 1, h0, l0 + (f + 1) * ((h0 - l0) / parts))
        tag, l, h = propagate(*eliminate(*propagate(tag, l, h, 3), sweeps=3), 1)
        nl, nh = np.full(lo.shape, np.inf), np.full(lo.shape, -np.inf)
        np.minimum.at(nl, tag, l)
        np.maximum.at(nh, tag, h)
        lo, hi = lo.copy(), hi.copy()
        lo[rows], hi[rows] = np.maximum(lo[rows], nl[rows]), np.minimum(hi[rows], nh[rows])
        ok = (lo <= hi).all(1)
        W, lo, hi = W[ok], lo[ok], hi[ok]
    return W, lo, hi


def keys(W):
    k = np.zeros(len(W), np.int64)
    for j in range(W.shape[1]):
        k = 3 * k + W[:, j]
    return k


def extend(W, lo, hi, cols=None):
    """all words of length n+1 whose two subwords of length n are in the (sorted) list, minus those proved empty.
    The source words u are processed in blocks of BLOCK; every row is contracted on its own, so the result does not depend
    on the blocks. cols: keep only these columns of the enclosures (to save memory)."""
    n = W.shape[1]
    k = keys(W)
    assert (np.diff(k) > 0).all()
    out = []
    for b0 in range(0, len(k), BLOCK):
        u0 = np.arange(b0, min(b0 + BLOCK, len(k)))
        q = 3 * (k[u0] % 3 ** (n - 1))                                        # u = q0 w, v = w q1: key(v) in q, q+1, q+2
        u = np.repeat(u0, 3)
        want = np.repeat(q, 3) + np.tile(np.arange(3), len(u0))
        v = np.minimum(np.searchsorted(k, want), len(k) - 1)
        ok = k[v] == want
        u, v = u[ok], v[ok]
        W2 = np.concatenate([W[u], W[v][:, -1:]], 1)
        cell = CELL[W2[:, -2], W2[:, -1]]
        lo2 = np.concatenate([lo[u], np.maximum(lo[v][:, -1:], cell[:, :1])], 1)
        hi2 = np.concatenate([hi[u], np.minimum(hi[v][:, -1:], cell[:, 1:])], 1)
        lo2[:, 1:-1], hi2[:, 1:-1] = np.maximum(lo2[:, 1:-1], lo[v][:, :-1]), np.minimum(hi2[:, 1:-1], hi[v][:, :-1])
        ok = (lo2 <= hi2).all(1)
        if n >= 17:
            W3, lo3, hi3 = propagate(W2[ok], lo2[ok], hi2[ok], 2)
            W3, lo3, hi3 = eliminate(W3, lo3, hi3, rounds=1, sweeps=3)
            W3, lo3, hi3 = focus(W3, lo3, hi3, PAST, 2)
            W3, lo3, hi3 = bisect(W3, lo3, hi3, tol=0.11, rounds=1)
        else:
            W3, lo3, hi3 = bisect(*propagate(*eliminate(*propagate(W2[ok], lo2[ok], hi2[ok], 3 if n > 6 else 10)), 2))
        if cols is not None:
            lo3, hi3 = lo3[:, cols], hi3[:, cols]
        out.append((W3, np.ascontiguousarray(lo3), np.ascontiguousarray(hi3)))
    return tuple(np.concatenate([o[j] for o in out]) for j in range(3))


def graph():
    """states = words of length m, edges = words of length m+1; returns U, V (edge U -> V) and the enclosure of x_now"""
    W = np.array([[0], [1], [2]], np.int8)
    W, lo, hi = propagate(W, CELL[3, :, :1].copy(), CELL[3, :, 1:].copy(), 3)
    m = PAST + 1 + FUTURE
    for n in range(2, m + 1):
        W, lo, hi = extend(W, lo, hi)
        while True:                                                           # a word on a bi-infinite path has neighbours
            k = keys(W)
            ok = np.isin(k % 3 ** (n - 1), k // 3) & np.isin(k // 3, k % 3 ** (n - 1))
            if ok.all():
                break
            W, lo, hi = W[ok], lo[ok], hi[ok]
        log('shift',n,len(W))
    k = keys(W)
    c = PAST
    W1, lo1, hi1 = extend(W, lo, hi, cols=[c, c + 1])                         # edges: only positions c, c+1 are used below
    k1 = keys(W1)
    U, V = np.searchsorted(k, k1 // 3), np.searchsorted(k, k1 % 3 ** m)
    while True:
        ok = np.isin(np.arange(len(k)), U) & np.isin(np.arange(len(k)), V)
        if ok.all():
            break
        new, e = np.cumsum(ok) - 1, ok[U] & ok[V]
        U, V, lo1, hi1, W, lo, hi, k = new[U[e]], new[V[e]], lo1[e], hi1[e], W[ok], lo[ok], hi[ok], k[ok]
    N = len(k)
    I0 = np.maximum(lo[:, c], np.maximum(emin(U, lo1[:, 0], N), emin(V, lo1[:, 1], N)))
    I1 = np.minimum(hi[:, c], np.minimum(emax(U, hi1[:, 0], N), emax(V, hi1[:, 1], N)))
    assert (I0 <= I1).all() and np.all(np.abs(I0) <= M) and np.all(np.abs(I1) <= M)
    return W, U, V, I0, I1, lo, hi


def emax(idx, val, N):
    r = np.full(N, -np.inf)
    np.maximum.at(r, idx, val)
    return r


def emin(idx, val, N):
    return -emax(idx, -val, N)


# ---------------------------------------------------------------------------------------------------------------------
# Step 3: the multiplicity certificate (README sections 3 and 4)

class Certificate:
    def __init__(self, U, V, I0, I1):
        self.U, self.V, self.I0, self.I1, self.N = U, V, I0, I1, len(I0)

    def choose_slopes(self, crit):
        """mu_k ~ V_{k+1}/V_k and s_k ~ V_{k-1}/V_k: a heuristic choice, any values are allowed"""
        U, V, N = self.U, self.V, self.N
        cold = not hasattr(self,'mu')
        mu,s = (np.zeros(N),np.zeros(N)) if cold else (self.mu,self.s)
        for _ in range(24 if cold else 5):
            l, h, ok = inv(2 * a * self.I0 + mu, 2 * a * self.I1 + mu)
            ok = ok & ~crit
            B0, B1 = emin(U, np.where(ok, b * l, -9)[V], N), emax(U, np.where(ok, b * h, 9)[V], N)
            l, h, ok = inv(2 * a * self.I0 - b * s, 2 * a * self.I1 - b * s)
            ok = ok & ~crit
            C0, C1 = emin(V, np.where(ok, -h, -9)[U], N), emax(V, np.where(ok, -l, 9)[U], N)
            mu = np.where(np.maximum(-B0, B1) < 0.35, (B0 + B1) / 2, 0)
            s = np.where(np.maximum(-C0, C1) < 1.2, (C0 + C1) / 2, 0)
        self.mu, self.s, self.crit = mu, s, crit
        theta = (b * s - mu) / (2 * a)
        self.alpha = np.maximum(np.maximum(self.I0 - theta, theta - self.I1) - PAD, 0)          # |x - theta| >= alpha
        self.zeta = np.maximum(np.abs(self.I0 - theta), np.abs(self.I1 - theta)) + PAD          # |x - theta| <= zeta

    def start(self, v):
        """the trivial bounds tau_k >= |V_{k+1} - mu_k V_k| and sigma_k >= |V_{k-1} - s_k V_k|"""
        U, V, N = self.U, self.V, self.N
        return up(emax(U, v[V], N) + np.abs(self.mu) * v), up(emax(V, v[U], N) + np.abs(self.s) * v)

    def sweep(self, v, tau, sig, real=False):
        """lemma 1 (ii), (iii): new bounds tau, sigma from old ones. real=True: V is the difference of two real orbits (all states
        may be used, the midpoint lies in I). real=False: complex V, |V_k| <= v_k; critical neighbours give only the trivial bound."""
        U, V, N, mu, s = self.U, self.V, self.N, self.mu, self.s
        r = 0 if real else a * v
        use = np.ones(N, bool) if real else ~self.crit
        l, h, ok = inv(2 * a * self.I0 + mu - r, 2 * a * self.I1 + mu + r)
        t = up(dist(b * l[V], b * h[V], mu[U]) * v[U] + tau[V] * dist(l, h, 0)[V])
        t = np.where((ok & use)[V], t, np.inf)
        ntau = emax(U, np.minimum(t, up(v[V] + np.abs(mu[U]) * v[U])), N)
        l, h, ok = inv(2 * a * self.I0 - b * s - r, 2 * a * self.I1 - b * s + r)
        t = up(dist(-h[U], -l[U], s[V]) * v[V] + b * sig[U] * dist(l, h, 0)[U])
        t = np.where((ok & use)[U], t, np.inf)
        nsig = emax(V, np.minimum(t, up(v[U] + np.abs(s[V]) * v[V])), N)
        return ntau, nsig

    def real_diameter(self):
        """w_k >= |x_k - x'_k| for any two real orbits on the same path"""
        w = up(self.I1 - self.I0)
        tau, sig = self.start(w)
        for _ in range(38):
            nt, ns = self.sweep(w, tau, sig, real=True)
            tau, sig = np.minimum(tau, nt), np.minimum(sig, ns)
            ok = self.alpha > 1e-4
            w = np.minimum(w, np.where(ok, up((tau + b * sig) / (2 * a * np.where(ok, self.alpha, 1))), np.inf))
        return w

    def search(self):
        """find slopes, critical states and radii v (no rigour here): push v up until the inequalities of verify() hold"""
        N, slack = self.N, 1.0005
        self.choose_slopes(np.zeros(N, bool))
        v = self.real_diameter() * slack + 1e-9
        for outer in range(400):
            tau, sig, changed = np.zeros(N), np.zeros(N), False
            crit_acc = self.crit.copy()
            for inner in range(400):
                nt, ns = self.sweep(v, tau, sig)
                nt, ns = np.maximum(tau, nt * slack), np.maximum(sig, ns * slack)
                T = (nt + b * ns) * slack + 1e-11
                disc = self.alpha ** 2 - T / a
                crit_acc |= (disc <= 1e-12)
                if (crit_acc & ~self.crit).any():
                    changed = True
                r = np.where(crit_acc, self.zeta + np.sqrt(self.zeta ** 2 + T / a), self.alpha - np.sqrt(np.maximum(disc, 0)))
                nv = np.maximum(v, r + 1e-10)
                step = max((nv - v).max(), (nt - tau).max(), (ns - sig).max())
                v, tau, sig = nv, nt, ns
                if (changed and inner >= 6) or step < 1e-9:
                    break
            crit = crit_acc
            if v.max() > 1:
                raise SystemExit("no certificate with these parameters")
            if not changed:
                self.v = v
                return outer
            self.choose_slopes(crit)
            if outer%5==0:
                log("search progress",outer,crit.sum(),v.max())
        raise SystemExit("search did not stop")

    def verify(self):
        """the hypotheses of the multiplicity lemma, with all rounding outward; raises if one of them fails"""
        v, al, ze, crit = self.v, self.alpha, self.zeta, self.crit
        w = self.real_diameter()
        tau, sig = self.start(v)
        for _ in range(95):                                                  # every sweep keeps valid bounds valid
            nt, ns = self.sweep(v, tau, sig)
            tau, sig = np.minimum(tau, nt), np.minimum(sig, ns)
        T = up(tau + b * sig)
        plain = (v <= al) & (up(w) < v) & (a * v * (2 * al - v) * (1 - 1e-9) - 1e-13 > T)
        critical = (v > ze) & (a * (v - ze) ** 2 * (1 - 1e-9) - 1e-13 > up(a * ze ** 2 + T))
        if not np.where(crit, critical, plain).all():
            raise SystemExit("certificate rejected")


# ---------------------------------------------------------------------------------------------------------------------
# Step 4: spectral radius

def radius(U, V, weight):
    """a rational lambda with A x <= lambda x for a positive integer vector x, A_{uv} = weight[v] on edges; exact integers"""
    N = len(weight)
    x = np.ones(N)
    for _ in range(450):
        x = np.bincount(U, weight[V] * x[V], N)
        x = x / x.max() + 1e-9
    X = [int(t * 2 ** 50) + 1 for t in x]
    Y = [0] * N
    for u, t in zip(U.tolist(), V.tolist()):
        Y[u] += int(weight[t]) * X[t]
    lam = max(Fraction(y, z) for y, z in zip(Y, X))
    assert all(z > 0 and y * lam.denominator <= lam.numerator * z for y, z in zip(Y, X))
    return lam


# ---------------------------------------------------------------------------------------------------------------------
# Step 2b: local refinement near the fold (README section 5). Rigour sits in window_box() and in the edge rule of refine().

def focus(tag, lo, hi, c, sweeps=1):
    """Project both tails onto x_c, solve a quadratic inclusion, then back-substitute."""
    n = lo.shape[1]
    L, H = np.ascontiguousarray(lo.T), np.ascontiguousarray(hi.T)
    for _ in range(sweeps):
        if not len(tag):
            break
        C = (L+H)*0.5
        W = (H-L)*0.5 + 2e-15
        A = np.zeros_like(C)
        D, E = L-C-PAD, H-C+PAD
        for direction in (1, -1):
            # For j=i+direction already have V_j = A_j V_i + [D_j,E_j].
            # Outer coefficient of V_j in the equation at i is f.
            f, g = (1., b) if direction==1 else (-b, -1.)
            for i in (range(n-2,c,-1) if direction==1 else range(1,c)):
                j = i + direction
                v = 2*a*C[i] + f*A[j]
                t = np.where(np.abs(v) >= 0.25, 1/np.where(np.abs(v)>=0.25,v,1), 0.)
                err = 1 - a*C[i]*C[i] + b*C[i-1] - C[i+1]
                lin = t*(err - f*D[j])
                alt = t*(err - f*E[j])
                sq = -a*t*W[i]*W[i]
                pad = np.abs(1-t*v)*W[i]+PAD
                dl = np.minimum(lin,alt)+np.minimum(sq,0)-pad
                dh = np.maximum(lin,alt)+np.maximum(sq,0)+pad
                ok = (t != 0) & (dh-dl < 2*W[i])
                A[i] = np.where(ok, t*g, 0)
                D[i] = np.where(ok, dl, D[i])
                E[i] = np.where(ok, dh, E[i])
        # a(x_c-z)^2 in an interval, using residuals in *absolute* coordinates.
        z = (b*A[c-1]-A[c+1])/(2*a)
        const = (1+b*C[c-1]-C[c+1])/a + z*z-2*z*C[c]
        q0 = const + (b*D[c-1]-E[c+1])/a - PAD
        q1 = const + (b*E[c-1]-D[c+1])/a + PAD
        large = np.sqrt(np.maximum(0,q1))+PAD
        small = np.maximum(0,np.sqrt(np.maximum(0,q0))-PAD)
        low = np.maximum(L[c], z-large-PAD)
        high = np.minimum(H[c], z+large+PAD)
        L[c] = np.where(low>z-small+PAD,np.maximum(low,z+small-PAD),low)
        H[c] = np.where(high<z+small-PAD,np.minimum(high,z-small+PAD),high)
        for group,step in ((range(c+1,n-1),1),(range(c-1,0,-1),-1)):
            for i in group:
                j = i-step
                l = A[i]*(L[j]-C[j])
                h = A[i]*(H[j]-C[j])
                L[i] = np.maximum(L[i],C[i]+np.minimum(l,h)+D[i]-PAD)
                H[i] = np.minimum(H[i],C[i]+np.maximum(l,h)+E[i]+PAD)
        ok = (q1>=0)&(L<=H).all(axis=0)
        tag = tag[ok]
        L, H = L[:,ok].copy(), H[:,ok].copy()
    return tag, L.T, H.T


def window_box(words, c, path, base_lo, base_hi, depth=0, tol=0.0):
    """enclosure [lo, hi] of x at position c for every orbit whose code contains the word (row of words); lo > hi: no orbit.
    Intersect all shifted orbit boxes before applying the contractors."""
    n = words.shape[1]
    m = base_lo.shape[1]
    L, H = np.full(words.shape, -M), np.full(words.shape, M)
    assert path.shape == (len(words), n - m + 1)
    for j in range(path.shape[1]):
        L[:,j:j+m] = np.maximum(L[:,j:j+m], base_lo[path[:,j]])
        H[:,j:j+m] = np.minimum(H[:,j:j+m], base_hi[path[:,j]])
    tag = np.flatnonzero((L<=H).all(axis=1))
    tag, L, H = propagate(tag, L[tag], H[tag], 2)
    tag, L, H = propagate(*eliminate(tag, L, H, rounds=1, sweeps=3), 1)
    tag, L, H = focus(tag, L, H, c, 2)
    if depth:
        tag, L, H = bisect(tag, L, H, rounds=1)
        tag, L, H = propagate(*eliminate(tag, L, H, rounds=2, sweeps=5), 2)
    if depth:
        tag, L, H = focus(tag, L, H, c, 3)
    # Ordered by original word and then by position. Only refine the two
    # extreme pieces in each group. All interior pieces remain in the hull.
    for _ in range(depth):
        if not len(tag):
            break
        sep = tag[1:] != tag[:-1]
        cut = (np.r_[True, sep] | np.r_[sep, True]) & (H[:,c]-L[:,c] > tol)
        if not np.any(cut):
            break
        split = np.flatnonzero(cut)
        x = np.repeat(np.arange(len(tag)), 1+cut)
        where = np.flatnonzero(x[1:] == x[:-1])
        mid = (L[split,c]+H[split,c])/2
        tag, L, H = tag[x], L[x], H[x]
        H[where,c], L[where+1,c] = mid, mid
        sub = np.column_stack((where,where+1)).reshape(-1)
        keep = ~cut[x]
        pos, l, h = propagate(sub, L[sub], H[sub], 1)
        pos, l, h = focus(pos, l, h, c, 2)
        keep[pos] = True
        L[pos], H[pos] = l, h
        tag, L, H = tag[keep], L[keep], H[keep]
    l, h = L[:,c], H[:,c]
    lo, hi = np.full(len(words), np.inf), np.full(len(words), -np.inf)
    np.minimum.at(lo, tag, l)
    np.maximum.at(hi, tag, h)
    return lo, hi


def adjacency(U, V, N):
    o = np.argsort(U, kind="stable")
    p = np.argsort(V, kind="stable")
    return (V[o], np.searchsorted(U[o], np.arange(N + 1))), (U[p], np.searchsorted(V[p], np.arange(N + 1)))


def walks(starts, adj, r):
    """all walks of r steps from each start: (index of the start, the r states visited)"""
    nb, st = adj
    idx, seq, last = np.arange(len(starts)), np.zeros((len(starts), 0), np.int64), starts.copy()
    for _ in range(r):
        cnt = st[last + 1] - st[last]
        rep = np.repeat(np.arange(len(last)), cnt)
        nxt = nb[st[last][rep] + np.arange(len(rep)) - np.repeat(np.cumsum(cnt) - cnt, cnt)]
        idx, seq, last = idx[rep], np.concatenate([seq[rep], nxt[:, None]], 1), nxt
    return idx, seq


def cross(na, nb):
    """for groups of sizes na, nb (laid out as na rows then nb rows from start s), all pairs (i, j): offsets from s"""
    tot = na * nb
    g = np.repeat(np.arange(len(na)), tot)
    loc = np.arange(tot.sum()) - np.repeat(np.cumsum(tot) - tot, tot)
    return g, loc // nb[g], na[g] + loc % nb[g]


def join(ea, ka, xa, eb, kb, xb):
    """all pairs (xa[i], xb[j]) with ea[i] == eb[j] and ka[i] == kb[j]"""
    e, k = np.concatenate([ea, eb]), np.concatenate([ka, kb])
    side, x = np.concatenate([np.zeros(len(ea), int), np.ones(len(eb), int)]), np.concatenate([xa, xb])
    o = np.lexsort((side, k, e))
    e, k, side, x = e[o], k[o], side[o], x[o]
    new = np.concatenate([[True], (e[1:] != e[:-1]) | (k[1:] != k[:-1])])
    gid = np.cumsum(new) - 1
    ng = gid[-1] + 1
    na, nb = np.bincount(gid[side == 0], minlength=ng), np.bincount(gid[side == 1], minlength=ng)
    g, i, j = cross(na, nb)
    s = np.flatnonzero(new)
    return x[s[g] + i], x[s[g] + j]


def refine(W, U, V, I0, I1, base_lo, base_hi, centres, J, depth, tol):
    """Two directed radii. Lift all compatible walks, joining on the exact overlap."""
    N, m = W.shape
    assert m <= 39
    back, ahead = np.zeros(N,int), np.zeros(N,int)
    back[centres], ahead[centres] = 3, 8
    p = W[:, PAST-1]
    core = centres[(I0[centres] < CELL[p[centres],1,1]+0.008) &
                   (I1[centres] > CELL[p[centres],1,0]-0.008)]
    back[core], ahead[core] = 4, 10
    log("tier sizes: centres", len(centres), "core", len(core))
    for _ in range(max(back.max(),ahead.max())):
        np.maximum.at(back, U, back[V]-1)
        np.maximum.at(ahead, V, ahead[U]-1)
    assert (back[V]<=back[U]+1).all() and (ahead[U]<=ahead[V]+1).all()
    assert m+back.max()+ahead.max()<=39
    succ, pred = adjacency(U,V,N)
    S, KEY, L0, L1 = [], [], [], []
    for r in range(back.max()+1):
      for f in range(ahead.max()+1):
        ss = np.flatnonzero((back==r)&(ahead==f))
        if not len(ss):
            continue
        if r+f==0:
            S.append(ss); KEY.append(keys(W[ss])); L0.append(I0[ss]); L1.append(I1[ss])
            continue
        bi, bseq = walks(ss, pred, r)
        fi, fseq = walks(ss, succ, f)
        bc, fc = np.bincount(bi, minlength=len(ss)), np.bincount(fi, minlength=len(ss))
        assert np.all(np.diff(bi)>=0) and np.all(np.diff(fi)>=0)
        g, i, j = cross(bc, fc)
        bsel, fsel = (np.cumsum(bc) - bc)[g] + i, (np.cumsum(fc) - fc)[g] + j - bc[g]
        for j0 in range(0,len(g),WBLOCK):
            sl = slice(j0,j0+WBLOCK)
            s = ss[g[sl]]
            left,right = bseq[bsel[sl]][:,::-1], fseq[fsel[sl]]
            words = np.concatenate([W[left,0],W[s],W[right,-1]],1)
            path = np.concatenate([left,s[:,None],right],1)
            lo,hi = window_box(words,r+PAST,path,base_lo,base_hi, depth if r>=3 and f>=7 else 0,tol)
            lo,hi = np.maximum(lo,I0[s]),np.minimum(hi,I1[s])
            ok = lo<=hi
            S.append(s[ok]); KEY.append(keys(words[ok])); L0.append(lo[ok]); L1.append(hi[ok])
        if r+f>=7:
            log("  windows",r,f,len(g))
    S, KEY, L0, L1 = map(np.concatenate, (S, KEY, L0, L1))
    # For every base edge s -> t, the overlap is a suffix of the source
    # and a prefix of the target. Join extended states in blocks of edges.
    order = np.argsort(S,kind="stable")
    start = np.searchsorted(S[order],np.arange(N+1))
    power = 3**np.arange(40,dtype=np.int64)
    def copies(states):
        counts = start[states+1]-start[states]
        edge = np.repeat(np.arange(len(states)),counts)
        pos = np.arange(len(edge))-np.repeat(np.cumsum(counts)-counts,counts)
        return edge,order[start[states[edge]]+pos]
    EU, EV = [], []
    for i in range(0,len(U),8192):
        u,v = U[i:i+8192],V[i:i+8192]
        eu,s = copies(u)
        ev,t = copies(v)
        if not len(s) or not len(t):
            continue
        length = m-1+back[v]+ahead[u]
        drop = 1+ahead[v]-ahead[u]
        a,bb = join(eu, KEY[s]%power[length[eu]],s,ev,KEY[t]//power[drop[ev]],t)
        EU.append(a); EV.append(bb)
    EU, EV = np.concatenate(EU), np.concatenate(EV)
    M = len(S)
    while True:                                                               # keep only states on bi-infinite paths
        ok = np.isin(np.arange(M), EU) & np.isin(np.arange(M), EV)
        if ok.all():
            break
        new, e = np.cumsum(ok) - 1, ok[EU] & ok[EV]
        EU, EV, L0, L1, S, M = new[EU[e]], new[EV[e]], L0[ok], L1[ok], S[ok], int(ok.sum())
    return EU, EV, L0, L1, S


def upper_bound():
    """Part U: proves h <= u and returns u as a decimal string (rounded up)"""
    W, U, V, I0, I1, base_lo, base_hi = graph()
    log("graph: words of length", W.shape[1], "| states", len(W), "| edges", len(U), "| widest enclosure %.4f" % (I1 - I0).max())
    centres = np.flatnonzero((I0 < NEAR[1]) & (I1 > NEAR[0]))
    U, V, I0, I1, S = refine(W, U, V, I0, I1, base_lo, base_hi, centres, J, DEPTH, TOL)
    log("refined near the fold: centres", len(centres), "| states", len(I0), "| edges", len(U))
    cert = Certificate(U, V, I0, I1)
    log("widest", max(I1-I0))
    outer = cert.search()
    log("search: critical states", int(cert.crit.sum()), "after", outer, "rounds | largest radius %.4f" % cert.v.max())
    assert np.isfinite(cert.v).all() and np.all((0 < cert.v) & (cert.v <= 1))
    cert.verify()
    log("certificate verified")
    lam = radius(U, V, np.where(cert.crit, 2, 1))
    iv.prec = 100
    top = iv.log(iv.mpf(lam.numerator) / iv.mpf(lam.denominator))             # an interval that contains log(lambda)
    units = int(float(mp.mpf(top.b)) * 10 ** 8) + 1                           # round up to 8 decimals ...
    assert (iv.mpf(units) / 10 ** 8 > top) is True                            # ... and check it in interval arithmetic
    log("spectral radius <=", float(lam), "| h <=", units / 10 ** 8)
    return "0.%08d" % units


# =====================================================================================================================

def main():
    hi = upper_bound()
    log("h in [0.46469, %s]" % hi)
    print(json.dumps({"interval": ["0.46469", hi]}))


if __name__ == "__main__":
    main()
    sys.stdout.flush()
