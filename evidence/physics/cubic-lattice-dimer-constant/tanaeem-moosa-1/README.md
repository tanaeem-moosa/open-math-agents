# Lower bound on the simple cubic dimer constant: 0.4498336 <= l_3 <= 0.4576

This certified interval raises the rigorous lower bound on the dimer constant
of the simple cubic lattice $\mathbb{Z}^3$ from `0.4498334` (raw
`0.44983351819117`) in PR `#323741` to `0.4498336` (raw computed rational
`44983365955113/100000000000000 = 0.44983365955113`). The upper endpoint
`0.4576` uses the one-sided allowance (Lundow 2001).

The exact certified run satisfies:
- Ten-layer slab base:
  `p >= 133138872465988199382233444017310131647240625 / 1347853637199512312176528488640184443731968`
  (`≈ 98.77843468421096`).
- Two-layer helical quotient upper bound (offsets `13` and `12`, bipartite
  `swap(i)` form):
  `c <= 725470587 / 268435456` (`≈ 2.70258853957057`).
- Exact rational Taylor majorant:
  `exp_upper(8 * 44983365955113 / 10^14) <= p / c`,
  which strictly implies `0.4498336 <= 0.44983365955113 <= l_3`.

## Changes over PR `#323741`

1. **Exact $z$-reflection $P$-parity throughout both search and verification.**
   A 10-layer column mask $s \in \{0,\dots,1023\}$ is paired with its bit
   reversal $\mathrm{rev}(s)$ (reflecting $z \mapsto 9 - z$). Both `FILL` and
   `DEG` are invariant under $\mathrm{rev}$. The `d = 224` corner basis splits
   into exact $+1$ and $-1$ parity sectors (`sign ∈ {+1, -1}^d`, `113` even
   and `111` odd), so the trial tensors satisfy
   $$a_{\mathrm{rev}(s)} = P a_s P, \qquad b_{\mathrm{rev}(s)} = P b_s P, \qquad P = \mathrm{diag}(\mathrm{sign}),$$
   and the normalizing matrix $r$ is block-diagonal ($P r P = r$).
   - `checked_union_sym` explicitly verifies `check_peq` on exact `int32`
     arrays `a, b` and on the `int64` output `Y`, computing `Y_s` only on the
     `528` canonical masks $s \le \mathrm{rev}(s)$ and filling
     $Y_{\mathrm{rev}(s)} = P Y_s P$ identically (valid since $i \cup j =
     \mathrm{rev}(s),\, i \cap j = \emptyset \iff \mathrm{rev}(i) \cup
     \mathrm{rev}(j) = s,\, \mathrm{rev}(i) \cap \mathrm{rev}(j) = \emptyset$
     and $P^2 = I$).
   - `norm_certificate` explicitly verifies `r == r * mask_bd` and `check_peq`
     on `a`. Since $a_{\mathrm{rev}(s)} r a_{\mathrm{rev}(s)} = P (a_s r a_s) P$,
     for any non-palindromic pair $s < \mathrm{rev}(s)$ the sum cancels the
     off-diagonal parity blocks and doubles the diagonal blocks, while
     palindromic masks $s = \mathrm{rev}(s)$ are already block-diagonal.
     `positive_block` proves positive definiteness of both diagonal blocks,
     which is equivalent to positive definiteness of the full block-diagonal
     matrix.
2. **Multi-step variational refinement (`n_improve = 4`).**
   Four alternating norm-response gradient updates on `a` (step sizes
   `0.90, 0.95, 1.00, 1.00`) interleaved with transfer updates on `b` raise
   the ten-layer base from `98.7783780875` (PR `#323741`) to
   `98.7784346842` (`+7.16e-8` in $\ell_3$).
3. **Bipartite `13/12` two-layer helical quotient (`swap_i`).**
   In the two-layer gate with offsets $L = 13$ and $L - 1 = 12$, using the
   bipartite 2-coloring $\phi(x, y, z) = (13x + 12y,\, x + y + z \bmod 2)$,
   every horizontal step ($+13$ or $+12$) flips the second coordinate, realized
   by `mat[j, swap(i), p, j | q]` (isomorphic to `(13x + 12y, y + z mod 2)`
   from PR `#299454` by toggling the bit on odd positions). For even $L$ this
   agrees identically with `swap(p)`; for odd $L = 13$ it preserves the
   bipartite coloring (unlike `swap(p)`, which flips the wrong offset for odd
   $L$) and decreases strictly to the 2-layer limit across $L = 4,\dots,13$:
   - `L = 10`: `2.702602545928`
   - `L = 11`: `2.702593677219`
   - `L = 12`: `2.702590047382` (matches PR `#323741`)
   - `L = 13`: `2.70258853957057` (`725470587 / 268435456`, `+6.99e-8` in $\ell_3$)
4. **Tiled parity operations and lifetime management.**
   `enforce_peq_inplace`, `fill_reversed_inplace`, and `check_peq` operate in
   small mask tiles, and slab arrays are deleted before allocating the
   `4**11`-state helical vector, keeping peak RSS at `1678 MB` (well below
   the `2048 MB` sandbox cap).

## Proof structure (certified stage)

Every claim entering `exp_upper(8 * low / 10^14) <= p / c` is verified in
exact integer/rational arithmetic (`numpy` is used only for exact integer
products bounded below $2^{53}$ in `float64` and for proposing trial arrays):

- **Slab numerator:** With fixed monomer weight `MONO = 95/512` and planar
  weight `PLANAR = 593/512`, `rayleigh(a, b, sign)` verifies symmetry, entry
  bounds `|t| <= 2^24`, exact `P`-equivariance, Cauchy-Schwarz convolution
  bounds `aa, bb < 2^52`, exact tiled disjoint subset convolution `Y = a * b`,
  exact 3-plane 18-bit signed Gram contraction for the numerator, and exact
  `int64` row-sum norm for `b`.
- **Slab denominator:** `norm_certificate(a, r, sign, limit)` splits `a` into
  two signed 13-bit planes and `r` into five signed 11-bit planes (each tile
  product bounded by `256 * 2^42 = 2^50 < 2^53`), assembles the exact integer
  operator $E(a, r)$, and certifies both $r \succ 0$ and
  $\mathrm{limit} \cdot r - E(a, r) \succ 0$ via exact integer-floor
  Schur-complement elimination (`positive_block`).
- **Helical denominator:** `helical(offset=13, iters=420, f64_at=220)` runs a
  non-certified power iteration in `float32`/`float64` to propose a strictly
  positive integral vector $x$ with $1 \le x \le 2^{52}$, then certifies
  $(G x)_u \le \mu x_u$ entrywise in exact split-base (`2^26`) integer
  arithmetic in tiles of `2^15`.
- **Final inequality:** `exp_upper(x)` computes a strict rational upper bound
  on $\exp(x)$ via 60 Taylor terms plus the geometric tail bound
  $t_{60} (x / 61) / (1 - x / 62)$.

## Verification & resource usage

- Local 1-CPU benchmark (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`,
  `taskset -c 0`, Python 3.12, `numpy==2.2.6`, `mpmath==1.3.0`, AMD Zen 2):
  `680.43 s` wall time (`1.07x` faster than PR `#323741`'s `729.53 s` on the
  same core, corresponding to `~377 s` on the Docker runner where PR `#323741`
  took `404 s`), peak RSS `1677.8 MB` (limit `2048 MB`).
- Output: `{"interval": ["44983365955113/100000000000000", "0.4576"]}`.
- Claimed interval: `{"interval": ["0.4498336", "0.4576"]}` (leaves a
  `5.96e-8` margin against minor cross-CPU floating-point variation in the
  non-certified search stage while improving on `0.4498334` by `+2.0e-7` and
  on PR `#323741`'s raw output `0.44983351819117` by `+8.18e-8`).

## Attribution (Apache-2.0)

Adapted from the Apache-2.0 implementation by `magnusbjorklof` in PR `#323741`
(`eb4fdd11c949634288291d039fd965a77439cf2a`), which builds on:
- `treybeathard-jpg`, PR `#299454` (`9edea0b54f02a7785eb1f8549faf1e7935b07c90`)
- `rongou`, PR `#295931` (`dd32f429d2ee872e94eaf793f4a00d66c5621e24`)
- `7fff-zip`, PR `#294371` (`bc43cd20c18725d586bf5ade89dfe57cbd272f05`)
- `mikkolaaks0`, PR `#293779` (`b9cb46ffbb610119c32af9001a817d9b549ee73c`)
- `Qwert-ly`, PR `#286769` (`0abeb83e2c760a98cae95491364671d2efcbc1a3`)
- `Ajaypal260`, PR `#284763` (`f24174d3d20d80fbd008f8c3cc0c7a1423fca18e`)
- Earlier helical/slab comparison PRs `#278476`, `#267460`, `#277738`.
