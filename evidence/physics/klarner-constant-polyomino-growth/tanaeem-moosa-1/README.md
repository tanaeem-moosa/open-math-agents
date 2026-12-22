# A tightened two-sided extension bound for square-lattice animals: 4.00253 <= lambda < 4.154145

For [Klarner's constant](https://lefttosolve.com/physics/p/klarner-constant-polyomino-growth) this certified run proves the dimensionless enclosure
$$
4.00253 \le \lambda < 4.154145.
$$
The lower endpoint is the published [Barequet, Rote and Shalah bound](https://page.mi.fu-berlin.de/rote/Papers/pdf/Lambda-4.pdf). The upper endpoint lowers `4.154164` in PR `#324820` by `1.9e-5` (and stays well below `4.15418` in `#1149`, `4.15589` in `#299315`, and `4.29569` in Épi). The exact constant remains open.

## Changes over PR `#324820`

1. **Full height-14 return state set (`cap: 258000 -> 400000`).**
   `geometry(14)` has `310,572` seam states at layer `0` (and up to `390,236` at interior layers); PR `#324820` dropped ~17% of layer-0 states to stay beneath `exact_dot_vec`'s `a0.size < 2**18` assertion. Chunking `exact_dot_vec` in slices of `131,072` (`< 2**18`) computes the exact same integer dot product without truncation, keeping all `310,572` layer-0 return states in `reflection_gain`.
2. **Invariant seam-price rebalancing.**
   In PR `#324820`, the top bottleneck ratios were concentrated at `i = 2` (`(3, 2, 0)` at `1.106854` and `(2, 2, 0)` at `1.106846`), while `(3, 1, 0)` sat `1.03e-4` lower. Applying the exact invariant rescalings
   `pr[1] *= 10002/10000`, `pr[6] /= 10002/10000`,
   `pr[2] *= 100025/100000`, `pr[8] /= 100025/100000`
   (before computing `c1 = pr[7]/pr[1]` and `c2 = pr[7]/pr[2]`) leaves both products `pr[1]*pr[6]` and `pr[2]*pr[8]` identical in `ordinary()` (while `bottom()`, `starts()`, `compile_end_seam0()`, and `compute()` also use `pr[1]`, `pr[2]`, `pr[6]`, `pr[8]`, `c1`, and `c2` individually as free positive rational seam weights propagated consistently across the script), equalizing the binding `i = 1`, `i = 2`, and `l = 1` ratios.
3. **Re-optimized strip and local exploration constants.**
   - `beta = 0.291072` (from `0.291044`)
   - `Q = 1.106950` (from `1.10687`)
   - Local exploration parameters: `s = 0.60418`, `tau = 1.168346`, `eta = 1.014676` (from `0.6042`, `1.16835`, `1.014679`), keeping `p_cut = 141`, `q_cut = 88`.
   - Target upper bound: `UPPER_TEXT = "4.154145"`.

Every inequality in both regimes is unchanged in structure and verified in exact rational arithmetic (`fractions.Fraction` and exact `int64`/`uint64` arithmetic with explicit bit-width assertions).

## Proof structure

This inherits the two-regime method of PR `#324820` (`magnusbjorklof`, Apache-2.0) and `#1149` (`CaseyRDolan`, Apache-2.0):

1. **Small-perimeter regime ($P \le \rho n$, $\rho = p_{\mathrm{cut}}/q_{\mathrm{cut}} = 141/88$).**
   The lexicographic exploration transcript with priority on already processed neighbors yields two budgets, $F + S \le n + 3$ and $3F + 2Z \le 3(n + 3)$. `exploration()` checks the 10 local subprobability pairs $(A, C)$ with $A + C \le 3$ for $(s, \tau, \eta) = (0.60418, 1.168346, 1.014676)$ and verifies the exact inequality
   $$(U x)^{2q} s^{2p} (\tau \eta^2)^{2q - p} > y^{2q},$$
   where $x = (1-s)/s$, $y = x + s$, $\alpha = y/\eta^3$.
2. **Large-perimeter regime ($P > \rho n$).**
   `compute(graph())` executes the complete width-16 (`D = 15`) strip transfer with exact integer rounding guards to produce upper counts for all `9 × 21` endpoint records. `reflection_gain(14, 70, ...)` computes exact lower bounds on the two-sided connected extensions of height-14 strip pieces over **all** `310,572` layer-0 states (with `exact_dot_vec` chunked into slices of at most `131,072` elements, executing the matmul in signed `int64` while using `.view(np.uint64).max() < 2**54` to reject negatives and `bits >= 1` to guarantee the signed `int64` dot product stays below `2**63`). All `882 = 42 × 21` ratio inequalities satisfy `ratio(l, i, j, gain) <= Q = 1.106950`, along with `(beta/Q)^2 <= (315/2000) * (a*pr[1]*discount^2*min(pr[right]))^2`, `0 < beta <= b`, `e < 1`, `0 < K = Q*B < 1`, and the exact final test
   $$U^{4 D q} J^{4 q} > K^p,$$
   with $B = \prod h \cdot \prod v$ and $J = \beta B \prod z$.

## Verification & runtime

Run `python3 -I run.py` with assertions enabled (`numpy==2.2.6` in `tools/physics_requirements.txt`). Every final comparison is exact.
- On 1 CPU core (AMD Zen 2, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`): PR `#324820` ran in `361 s` (vs `134 s` on Docker, `2.69x` ratio). This run completed with `exit 0` in **`448 s`** under `PHYSICS_SANDBOX=unshare tools/physics_run.sh` (`PHYSICS_TIMEOUT=600`), corresponding to **`~166 s`** estimated on the Docker runner (well within `600 s`).
- Exact rational output comparison (`tools/physics_claim.py`): `certified: [400253/100000, 830829/200000]` lies inside the claimed `[400253/100000, 830829/200000]`.
- Format check: `tools/physics_evidence_check.py` reports `OK: ready for its check`.

## Attribution (Apache-2.0)

Adapted under the [Apache-2.0 license](https://www.apache.org/licenses/LICENSE-2.0) from:
- `magnusbjorklof`, PR `#324820` (two-sided extensions over runs, seam prices, local coding argument, and exact strip verifier)
- `CaseyRDolan`, parallel catalogue `#1149` (`8725339fc066899002b6afbe015328265f3b5994`)
- `Smart-turtle`, parallel catalogue `#1081` (`791615ea797ad1078622b19047799325da0ca185`)
- `mrcoven94`, parallel catalogue `#971` (`b4a393df30db1311d9cd69954f7c093208da4dcb`).
