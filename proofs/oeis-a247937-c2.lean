import OMAStatements.S_oeis_a247937_c2

-- Proof of oeis-a247937-c2 (Conjecture 4.4 of arXiv:1309.1679v9):
-- For all A != 0 with A not == 3 (mod 6) and all n > 0, infinitely many m > 0 satisfy
-- (m + n) | u A m + u A n.
-- Credit: @tanaeem-moosa

namespace OMA.P_oeis_a247937_c2

open OMA.S_oeis_a247937_c2

private abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

private def mk2 {R : Type*} (a b c d : R) : M2 R := Matrix.of ![![a, b], ![c, d]]

@[simp] private lemma mk2_00 {R : Type*} (a b c d : R) : mk2 a b c d 0 0 = a := rfl
@[simp] private lemma mk2_01 {R : Type*} (a b c d : R) : mk2 a b c d 0 1 = b := rfl
@[simp] private lemma mk2_10 {R : Type*} (a b c d : R) : mk2 a b c d 1 0 = c := rfl
@[simp] private lemma mk2_11 {R : Type*} (a b c d : R) : mk2 a b c d 1 1 = d := rfl

private lemma mk2_ext {R : Type*} {X Y : M2 R}
    (h00 : X 0 0 = Y 0 0) (h01 : X 0 1 = Y 0 1)
    (h10 : X 1 0 = Y 1 0) (h11 : X 1 1 = Y 1 1) : X = Y := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mk2_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    mk2 a b c d * mk2 e f g h =
      mk2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  apply mk2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mk2_add {R : Type*} [CommRing R] (a b c d e f g h : R) :
    mk2 a b c d + mk2 e f g h = mk2 (a + e) (b + f) (c + g) (d + h) := by
  apply mk2_ext <;> simp

private lemma mk2_sub {R : Type*} [CommRing R] (a b c d e f g h : R) :
    mk2 a b c d - mk2 e f g h = mk2 (a - e) (b - f) (c - g) (d - h) := by
  apply mk2_ext <;> simp

private lemma mk2_smul {R : Type*} [CommRing R] (r a b c d : R) :
    r • mk2 a b c d = mk2 (r * a) (r * b) (r * c) (r * d) := by
  apply mk2_ext <;> simp

private lemma mk2_one {R : Type*} [CommRing R] :
    (1 : M2 R) = mk2 1 0 0 1 := by
  apply mk2_ext <;> simp

private lemma mk2_neg_one {R : Type*} [CommRing R] :
    (-1 : M2 R) = mk2 (-1) 0 0 (-1) := by
  apply mk2_ext <;> simp

private lemma mk2_zero {R : Type*} [CommRing R] :
    (0 : M2 R) = mk2 0 0 0 0 := by
  apply mk2_ext <;> simp

private lemma mk2_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c d : R) : (mk2 a b c d).map f = mk2 (f a) (f b) (f c) (f d) := by
  apply mk2_ext <;> simp

private lemma mk2_eq_self {R : Type*} (X : M2 R) :
    X = mk2 (X 0 0) (X 0 1) (X 1 0) (X 1 1) := by
  apply mk2_ext <;> rfl

/-- Companion Lucas sequence `v(0) = 2`, `v(1) = A`, `v(n+2) = A * v(n+1) + v(n)`. -/
def v (A : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | n + 2 => A * v A (n + 1) + v A n

/-- Companion 2x2 matrix over `ℤ`. -/
def T (A : ℤ) : M2 ℤ := mk2 A 1 1 0

private lemma u_neg (A : ℤ) : ∀ k : ℕ, u (-A) k = (-1) ^ (k + 1) * u A k
  | 0 => by simp [u]
  | 1 => by simp [u]
  | k + 2 => by
    simp only [u, u_neg A (k + 1), u_neg A k]
    ring

private lemma T_pow_succ (A : ℤ) : ∀ k : ℕ,
    T A ^ (k + 1) = mk2 (u A (k + 2)) (u A (k + 1)) (u A (k + 1)) (u A k)
  | 0 => by
    rw [pow_one]; simp [T, u]
  | k + 1 => by
    rw [pow_succ, T_pow_succ A k, T, mk2_mul]
    apply mk2_ext <;> simp [u] <;> ring

private lemma T_pow_01 (A : ℤ) (k : ℕ) : (T A ^ k) 0 1 = u A k := by
  cases k with
  | zero => simp [u]
  | succ k => simp [T_pow_succ]

private lemma T_pow_det (A : ℤ) (k : ℕ) : (T A ^ k).det = (-1 : ℤ) ^ k := by
  rw [Matrix.det_pow]
  have : (T A).det = -1 := by simp [T, Matrix.det_fin_two]
  rw [this]

private lemma T_pow_trace (A : ℤ) : ∀ k : ℕ, (T A ^ k).trace = v A k
  | 0 => by simp [v, Matrix.trace_fin_two]
  | 1 => by simp [T, v, Matrix.trace_fin_two]
  | k + 2 => by
    have hCH : T A ^ 2 = A • T A + 1 := by
      rw [sq, T, mk2_mul, mk2_smul, mk2_one, mk2_add]
      apply mk2_ext <;> simp
    have hrec : T A ^ (k + 2) = A • T A ^ (k + 1) + T A ^ k := by
      calc T A ^ (k + 2) = T A ^ k * T A ^ 2 := by rw [← pow_add]
        _ = T A ^ k * (A • T A + 1) := by rw [hCH]
        _ = A • (T A ^ k * T A) + T A ^ k := by
          rw [mul_add, mul_one, Matrix.mul_smul]
        _ = A • T A ^ (k + 1) + T A ^ k := by rw [pow_succ]
    rw [hrec, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        T_pow_trace A (k + 1), T_pow_trace A k]
    simp [v]

private lemma T_pow_decomp (A : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    T A ^ d = u A (d - 1) • (1 : M2 ℤ) + u A d • T A := by
  cases d with
  | zero => omega
  | succ k =>
    rw [T_pow_succ, mk2_one, T, mk2_smul, mk2_smul, mk2_add]
    apply mk2_ext <;> simp [u] <;> ring

private lemma T_map_pow {R : Type*} [CommRing R] (f : ℤ →+* R) (A : ℤ) :
    ∀ k : ℕ, (T A ^ k).map f = (mk2 (f A) 1 1 0) ^ k
  | 0 => by rw [pow_zero, pow_zero, mk2_one, mk2_one, mk2_map]; simp
  | k + 1 => by
    rw [pow_succ, pow_succ, Matrix.map_mul, T_map_pow f A k, T, mk2_map]
    simp

/-- Universal Lucas LTE: for any `q : ℕ` with `q ≥ 1` and `d ≥ 1`,
`q ∣ u A d → q^(t + 1) ∣ u A (d * q^t)` (no primality of `q` needed). -/
private lemma lucas_lte_step (A : ℤ) {d q t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (h : (q : ℤ) ^ t ∣ u A d) : (q : ℤ) ^ (t + 1) ∣ u A (d * q) := by
  have hdec := T_pow_decomp A hd
  have hcomm : Commute (u A d • T A) (u A (d - 1) • (1 : M2 ℤ)) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, mul_one,
        Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_comm]
  have hpow : T A ^ (d * q) = ∑ j ∈ Finset.range (q + 1),
      ((q.choose j : ℕ) : ℤ) • ((u A d • T A) ^ j * (u A (d - 1) • (1 : M2 ℤ)) ^ (q - j)) := by
    rw [pow_mul, hdec, add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  rw [← T_pow_01, hpow]
  have hentry : (∑ j ∈ Finset.range (q + 1),
      ((q.choose j : ℕ) : ℤ) • ((u A d • T A) ^ j * (u A (d - 1) • (1 : M2 ℤ)) ^ (q - j))) 0 1 =
      ∑ j ∈ Finset.range (q + 1),
        (q.choose j : ℤ) * (u A d) ^ j * (u A (d - 1)) ^ (q - j) * (T A ^ j) 0 1 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_pow, one_pow,
      Matrix.smul_mul, Matrix.mul_smul, mul_one]
    congr 1; ext j; ring
  rw [hentry]
  refine Finset.dvd_sum fun j hj => ?_
  have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj1 : j = 1
    · subst hj1
      rw [Nat.choose_one_right, pow_one]
      have h1 : (q : ℤ) ^ (t + 1) ∣ (q : ℤ) * u A d := by
        rw [pow_succ, mul_comm ((q : ℤ) ^ t)]
        exact mul_dvd_mul_left (q : ℤ) h
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
    · have hge2 : 2 ≤ j := by omega
      have hpow_d : (q : ℤ) ^ (t + 1) ∣ (u A d) ^ j := by
        calc (q : ℤ) ^ (t + 1) ∣ (q : ℤ) ^ (2 * t) := pow_dvd_pow _ (by omega)
          _ = ((q : ℤ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ∣ (u A d) ^ 2 := pow_dvd_pow_of_dvd h 2
          _ ∣ (u A d) ^ j := pow_dvd_pow _ hge2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow_d _) _) _

private lemma lucas_lte (A : ℤ) {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (h : (q : ℤ) ∣ u A d) : ∀ t : ℕ, (q : ℤ) ^ (t + 1) ∣ u A (d * q ^ t)
  | 0 => by simpa using h
  | t + 1 => by
    have ih := lucas_lte A hd hq h t
    have hd' : 1 ≤ d * q ^ t := Nat.mul_pos hd (Nat.one_le_pow _ _ hq)
    rw [show d * q ^ (t + 1) = (d * q ^ t) * q by ring]
    exact lucas_lte_step A hd' (by omega) ih

/-- Adjugate of a 2x2 integer matrix. -/
private def adj2 (X : M2 ℤ) : M2 ℤ := mk2 (X 1 1) (-(X 0 1)) (-(X 1 0)) (X 0 0)

private lemma mul_adj2 (X : M2 ℤ) : X * adj2 X = X.det • (1 : M2 ℤ) := by
  rw [mk2_eq_self X, adj2, mk2_mul, mk2_one, mk2_smul]
  apply mk2_ext <;> simp [Matrix.det_fin_two] <;> ring

private lemma T_pow_sub_mul_sign (A : ℤ) {a b : ℕ} (hba : b ≤ a) :
    T A ^ (a - b) = (-1 : ℤ) ^ b • (T A ^ a * adj2 (T A ^ b)) := by
  have hmul : T A ^ b * adj2 (T A ^ b) = (-1 : ℤ) ^ b • (1 : M2 ℤ) := by
    rw [mul_adj2, T_pow_det]
  have hsign : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by rw [← mul_pow]; norm_num
  have hab : T A ^ a = T A ^ (a - b) * T A ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  calc T A ^ (a - b)
      = ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) • T A ^ (a - b) := by rw [hsign, one_smul]
    _ = (-1 : ℤ) ^ b • (T A ^ (a - b) * ((-1 : ℤ) ^ b • (1 : M2 ℤ))) := by
        rw [Matrix.mul_smul, mul_one, smul_smul]
    _ = (-1 : ℤ) ^ b • (T A ^ (a - b) * (T A ^ b * adj2 (T A ^ b))) := by rw [hmul]
    _ = (-1 : ℤ) ^ b • (T A ^ a * adj2 (T A ^ b)) := by rw [← Matrix.mul_assoc, ← hab]

private lemma u_add_mul_v (A : ℤ) {a b : ℕ} (hba : b ≤ a) :
    u A (a + b) + (-1 : ℤ) ^ b * u A (a - b) = u A a * v A b := by
  have h1 : u A (a + b) = (T A ^ a) 0 0 * (T A ^ b) 0 1 + (T A ^ a) 0 1 * (T A ^ b) 1 1 := by
    have := congr_fun (congr_fun (show T A ^ (a + b) = T A ^ a * T A ^ b by rw [pow_add]) 0) 1
    simpa [T_pow_01, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h2 : (-1 : ℤ) ^ b * u A (a - b) =
      (T A ^ a) 0 0 * (-(T A ^ b) 0 1) + (T A ^ a) 0 1 * (T A ^ b) 0 0 := by
    have h := congr_fun (congr_fun (T_pow_sub_mul_sign A hba) 0) 1
    have hsign : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by rw [← mul_pow]; norm_num
    rw [T_pow_01] at h
    have h' : u A (a - b) = (-1 : ℤ) ^ b *
        ((T A ^ a) 0 0 * (-(T A ^ b) 0 1) + (T A ^ a) 0 1 * (T A ^ b) 0 0) := by
      simpa [adj2, Matrix.mul_apply, Fin.sum_univ_two] using h
    rw [h', ← mul_assoc, hsign, one_mul]
  rw [h1, h2, ← T_pow_01, ← T_pow_trace, Matrix.trace_fin_two]
  ring

private lemma v_add_mul_u (A : ℤ) {a b : ℕ} (hba : b ≤ a) :
    u A (a + b) - (-1 : ℤ) ^ b * u A (a - b) = v A a * u A b := by
  have h1 : u A (a + b) = (T A ^ a) 0 0 * (T A ^ b) 0 1 + (T A ^ a) 0 1 * (T A ^ b) 1 1 := by
    have := congr_fun (congr_fun (show T A ^ (a + b) = T A ^ a * T A ^ b by rw [pow_add]) 0) 1
    simpa [T_pow_01, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h2 : (-1 : ℤ) ^ b * u A (a - b) =
      (T A ^ a) 0 0 * (-(T A ^ b) 0 1) + (T A ^ a) 0 1 * (T A ^ b) 0 0 := by
    have h := congr_fun (congr_fun (T_pow_sub_mul_sign A hba) 0) 1
    have hsign : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by rw [← mul_pow]; norm_num
    rw [T_pow_01] at h
    have h' : u A (a - b) = (-1 : ℤ) ^ b *
        ((T A ^ a) 0 0 * (-(T A ^ b) 0 1) + (T A ^ a) 0 1 * (T A ^ b) 0 0) := by
      simpa [adj2, Matrix.mul_apply, Fin.sum_univ_two] using h
    rw [h', ← mul_assoc, hsign, one_mul]
  have hdiff : ∀ k : ℕ, (T A ^ k) 0 0 - (T A ^ k) 1 1 = A * (T A ^ k) 0 1 := by
    intro k; cases k with
    | zero => simp
    | succ k' => rw [T_pow_succ]; simp [u]
  rw [h1, h2, ← T_pow_01, ← T_pow_trace, Matrix.trace_fin_two]
  have hswap : (T A ^ a) 0 1 * ((T A ^ b) 1 1 - (T A ^ b) 0 0) =
      (T A ^ b) 0 1 * ((T A ^ a) 1 1 - (T A ^ a) 0 0) := by
    have ha := hdiff a; have hb := hdiff b; linear_combination (T A ^ b) 0 1 * ha - (T A ^ a) 0 1 * hb
  linarith

private lemma sum_eq_u_v (A : ℤ) {K n : ℕ} (hK : Odd K) (hn : Odd n) (hKn : n ≤ K) :
    u A (2 * K - n) + u A n = u A K * v A (K - n) := by
  have hb_even : Even (K - n) := by
    rcases hK with ⟨a, rfl⟩; rcases hn with ⟨b, rfl⟩; exact ⟨a - b, by omega⟩
  have h := u_add_mul_v A (show K - n ≤ K by omega)
  rwa [show K + (K - n) = 2 * K - n by omega, show K - (K - n) = n by omega,
       hb_even.neg_one_pow, one_mul] at h

private lemma sum_eq_v_u (A : ℤ) {K n : ℕ} (hK : Even K) (hn : Odd n) (hKn : n ≤ K) :
    u A (2 * K - n) + u A n = v A K * u A (K - n) := by
  have hb_odd : Odd (K - n) := by
    rcases hK with ⟨a, rfl⟩; rcases hn with ⟨b, rfl⟩; exact ⟨a - b - 1, by omega⟩
  have h := v_add_mul_u A (show K - n ≤ K by omega)
  rw [show K + (K - n) = 2 * K - n by omega, show K - (K - n) = n by omega,
      hb_odd.neg_one_pow] at h
  linarith

/-- Cayley-Hamilton recurrence for `v`: `v(m + 2r) = v(r) * v(m + r) - (-1)^r * v(m)`. -/
private lemma v_ch (A : ℤ) (m r : ℕ) :
    v A (m + 2 * r) = v A r * v A (m + r) - (-1 : ℤ) ^ r * v A m := by
  have hCH : (T A ^ r) ^ 2 = v A r • T A ^ r - (-1 : ℤ) ^ r • (1 : M2 ℤ) := by
    have htr := T_pow_trace A r
    have hdet := T_pow_det A r
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    rw [sq, mk2_eq_self (T A ^ r), mk2_mul, mk2_smul, mk2_one, mk2_smul, mk2_sub]
    apply mk2_ext <;> simp [← htr, ← hdet] <;> ring
  have hm : T A ^ (m + 2 * r) = v A r • T A ^ (m + r) - (-1 : ℤ) ^ r • T A ^ m := by
    calc T A ^ (m + 2 * r) = T A ^ m * (T A ^ r) ^ 2 := by rw [← pow_mul, ← pow_add, mul_comm]
      _ = T A ^ m * (v A r • T A ^ r - (-1 : ℤ) ^ r • 1) := by rw [hCH]
      _ = v A r • (T A ^ m * T A ^ r) - (-1 : ℤ) ^ r • T A ^ m := by
          rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one]
      _ = v A r • T A ^ (m + r) - (-1 : ℤ) ^ r • T A ^ m := by rw [pow_add]
  have h := congr_arg Matrix.trace hm
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      T_pow_trace, T_pow_trace, T_pow_trace] at h
  exact h

private lemma v_dvd_v_odd_mul (A : ℤ) (r : ℕ) : ∀ t : ℕ, v A r ∣ v A ((2 * t + 1) * r)
  | 0 => by simp
  | t + 1 => by
    have ih := v_dvd_v_odd_mul A r t
    have hrec := v_ch A ((2 * t + 1) * r) r
    rw [show (2 * t + 1) * r + 2 * r = (2 * (t + 1) + 1) * r by ring,
        show (2 * t + 1) * r + r = (2 * t + 2) * r by ring] at hrec
    rw [hrec]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private lemma v_triple (A : ℤ) (r : ℕ) :
    v A (3 * r) = v A r * ((v A r) ^ 2 - 3 * (-1 : ℤ) ^ r) := by
  have h2 : v A (2 * r) = (v A r) ^ 2 - 2 * (-1 : ℤ) ^ r := by
    have h := v_ch A 0 r
    rw [zero_add, zero_add] at h
    have hv0 : v A 0 = 2 := rfl
    rw [hv0] at h
    linarith [sq (v A r)]
  have h3 := v_ch A r r
  rw [show r + 2 * r = 3 * r by ring, show r + r = 2 * r by ring, h2] at h3
  linarith

private lemma v_three_pow_dvd (A : ℤ) {r : ℕ} (hr : Even r) (h3 : (3 : ℤ) ∣ v A r) :
    ∀ k : ℕ, (3 : ℤ) ^ (k + 1) ∣ v A (r * 3 ^ k)
  | 0 => by simpa using h3
  | k + 1 => by
    have ih := v_three_pow_dvd A hr h3 k
    have hev : Even (r * 3 ^ k) := hr.mul_right _
    rw [show r * 3 ^ (k + 1) = 3 * (r * 3 ^ k) by ring, v_triple, hev.neg_one_pow, mul_one]
    have hfac : (3 : ℤ) ∣ (v A (r * 3 ^ k)) ^ 2 - 3 := by
      have h1 : (3 : ℤ) ∣ v A (r * 3 ^ k) := dvd_trans (dvd_pow_self 3 (by omega)) ih
      exact dvd_sub (dvd_pow h1 (by omega)) (dvd_refl 3)
    rw [pow_succ]
    exact mul_dvd_mul ih hfac

private lemma u_mod2_dvd_of_three_dvd (A : ℤ) (hA : Odd A) :
    ∀ m : ℕ, 3 ∣ m → (2 : ℤ) ∣ u A m := by
  have hper : ∀ k : ℕ, (2 : ℤ) ∣ u A (k + 3) - u A k := by
    intro k
    rcases hA with ⟨t, rfl⟩
    simp only [u]
    exact ⟨(2 * t * t + 2 * t + 1) * u (2 * t + 1) (k + 1) + t * u (2 * t + 1) k, by ring⟩
  intro m ⟨q, hq⟩
  subst hq
  induction q with
  | zero => simp [u]
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 3 by ring]
    simpa using dvd_add (hper (3 * q)) ih

private lemma v_mod2_dvd_of_three_dvd (A : ℤ) (hA : Odd A) :
    ∀ m : ℕ, 3 ∣ m → (2 : ℤ) ∣ v A m := by
  have hper : ∀ k : ℕ, (2 : ℤ) ∣ v A (k + 3) - v A k := by
    intro k
    rcases hA with ⟨t, rfl⟩
    simp only [v]
    exact ⟨(2 * t * t + 2 * t + 1) * v (2 * t + 1) (k + 1) + t * v (2 * t + 1) k, by ring⟩
  intro m ⟨q, hq⟩
  subst hq
  induction q with
  | zero => simp [v]
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 3 by ring]
    simpa using dvd_add (hper (3 * q)) ih

/-- Entrywise congruence mod `m` for `2x2` integer matrices. -/
private def MatCong (m : ℤ) (X Y : M2 ℤ) : Prop :=
  ∀ i j : Fin 2, m ∣ X i j - Y i j

private lemma matCong_refl (m : ℤ) (X : M2 ℤ) : MatCong m X X :=
  fun _ _ => by simp

private lemma matCong_of_dvd {m1 m2 : ℤ} {X Y : M2 ℤ}
    (hd : m1 ∣ m2) (h : MatCong m2 X Y) : MatCong m1 X Y :=
  fun i j => dvd_trans hd (h i j)

private lemma matCong_mul {m : ℤ} {X1 X2 Y1 Y2 : M2 ℤ}
    (h1 : MatCong m X1 Y1) (h2 : MatCong m X2 Y2) : MatCong m (X1 * X2) (Y1 * Y2) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have heq : (X1 i 0 * X2 0 j + X1 i 1 * X2 1 j) - (Y1 i 0 * Y2 0 j + Y1 i 1 * Y2 1 j) =
      (X1 i 0 - Y1 i 0) * X2 0 j + Y1 i 0 * (X2 0 j - Y2 0 j) +
      ((X1 i 1 - Y1 i 1) * X2 1 j + Y1 i 1 * (X2 1 j - Y2 1 j)) := by ring
  rw [heq]
  exact dvd_add
    (dvd_add (dvd_mul_of_dvd_left (h1 i 0) _) (dvd_mul_of_dvd_right (h2 0 j) _))
    (dvd_add (dvd_mul_of_dvd_left (h1 i 1) _) (dvd_mul_of_dvd_right (h2 1 j) _))

private lemma matCong_pow {m : ℤ} {X Y : M2 ℤ}
    (h : MatCong m X Y) : ∀ k : ℕ, MatCong m (X ^ k) (Y ^ k)
  | 0 => matCong_refl m 1
  | k + 1 => by rw [pow_succ, pow_succ]; exact matCong_mul (matCong_pow h k) h

private lemma matCong_crt {m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2)
    {X Y : M2 ℤ}
    (h1 : MatCong (m1 : ℤ) X Y) (h2 : MatCong (m2 : ℤ) X Y) :
    MatCong ((m1 * m2 : ℕ) : ℤ) X Y := by
  intro i j
  rw [Nat.cast_mul]
  exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd (h1 i j) (h2 i j)

private lemma matCong_entry_of_pow_one (A : ℤ) {M n : ℕ} (hn : Even n) (hnM : n ≤ M)
    (hM : MatCong (M : ℤ) (T A ^ M) 1) : (M : ℤ) ∣ u A (M - n) + u A n := by
  have hmul : T A ^ n * adj2 (T A ^ n) = 1 := by
    rw [mul_adj2, T_pow_det, hn.neg_one_pow, one_smul]
  have hsub : MatCong (M : ℤ) (T A ^ (M - n)) (adj2 (T A ^ n)) := by
    have h1 : T A ^ (M - n) = T A ^ M * adj2 (T A ^ n) := by
      rw [show T A ^ M = T A ^ (M - n) * T A ^ n by rw [← pow_add, Nat.sub_add_cancel hnM],
          Matrix.mul_assoc, hmul, mul_one]
    rw [h1]
    simpa [one_mul] using matCong_mul hM (matCong_refl (M : ℤ) (adj2 (T A ^ n)))
  have h01 := hsub 0 1
  simpa [T_pow_01, adj2, sub_neg_eq_add] using h01

private lemma matCong_entry_of_pow_neg_one (A : ℤ) {M n : ℕ} (hn : Odd n) (hnM : n ≤ M)
    (hM : MatCong (M : ℤ) (T A ^ M) (-1)) : (M : ℤ) ∣ u A (M - n) + u A n := by
  have hmul : T A ^ n * adj2 (T A ^ n) = -1 := by
    rw [mul_adj2, T_pow_det, hn.neg_one_pow, neg_one_smul]
  have hsub : MatCong (M : ℤ) (T A ^ (M - n)) (adj2 (T A ^ n)) := by
    have h1 : T A ^ (M - n) = -(T A ^ M * adj2 (T A ^ n)) := by
      rw [show T A ^ M = T A ^ (M - n) * T A ^ n by rw [← pow_add, Nat.sub_add_cancel hnM],
          Matrix.mul_assoc, hmul, mul_neg, mul_one, neg_neg]
    rw [h1]
    intro i j
    have hij := matCong_mul hM (matCong_refl (M : ℤ) (adj2 (T A ^ n))) i j
    have hneg : (-(T A ^ M * adj2 (T A ^ n))) i j - adj2 (T A ^ n) i j =
        -((T A ^ M * adj2 (T A ^ n)) i j - (-adj2 (T A ^ n) i j)) := by simp; ring
    rw [hneg]
    exact dvd_neg.mpr (by simpa [neg_mul, one_mul] using hij)
  have h01 := hsub 0 1
  simpa [T_pow_01, adj2, sub_neg_eq_add] using h01

private lemma mat_lift_two {X : M2 ℤ} {j : ℕ} (hj : 1 ≤ j)
    (h : MatCong ((2 : ℤ) ^ j) X 1) : MatCong ((2 : ℤ) ^ (j + 1)) (X ^ 2) 1 := by
  have hex : ∃ B : M2 ℤ, X = 1 + (2 : ℤ) ^ j • B := by
    refine ⟨Matrix.of fun i k => (X i k - (1 : M2 ℤ) i k) / (2 : ℤ) ^ j, ?_⟩
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Int.mul_ediv_cancel' (h i k)]; ring
  rcases hex with ⟨B, rfl⟩
  intro i k
  have hsq : (1 + (2 : ℤ) ^ j • B) ^ 2 - 1 =
      (2 : ℤ) ^ (j + 1) • B + (2 : ℤ) ^ (2 * j) • (B ^ 2) := by
    rw [sq, sq, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
        show j + j = 2 * j by omega]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      pow_succ, sq]
    ring
  have hval := congr_fun (congr_fun hsq i) k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hval
  rw [hval]
  exact dvd_add (dvd_mul_right _ _)
    (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _)

private lemma mat_lift_odd_neg_one {p j : ℕ} (hp : Odd p) (hj : 1 ≤ j)
    {X : M2 ℤ} (h : MatCong ((p : ℤ) ^ j) X (-1)) :
    MatCong ((p : ℤ) ^ (j + 1)) (X ^ p) (-1) := by
  have hex : ∃ B : M2 ℤ, X = (-1) + (p : ℤ) ^ j • B := by
    refine ⟨Matrix.of fun i k => (X i k - (-1 : M2 ℤ) i k) / (p : ℤ) ^ j, ?_⟩
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Int.mul_ediv_cancel' (h i k)]; ring
  rcases hex with ⟨B, rfl⟩
  have hcomm : Commute ((p : ℤ) ^ j • B) (-1 : M2 ℤ) := by
    simp [Commute, SemiconjBy]
  have hpow : ((-1 : M2 ℤ) + (p : ℤ) ^ j • B) ^ p =
      ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℤ) • (((p : ℤ) ^ j • B) ^ k * (-1 : M2 ℤ) ^ (p - k)) := by
    rw [add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  rw [hpow, Finset.sum_range_succ']
  have hk0 : (p.choose 0 : ℤ) • (((p : ℤ) ^ j • B) ^ 0 * (-1 : M2 ℤ) ^ (p - 0)) = -1 := by
    simp [hp.neg_one_pow]
  rw [hk0]
  intro i k
  simp only [Matrix.add_apply, Matrix.sub_apply, add_sub_cancel_right, Matrix.sum_apply]
  refine Finset.dvd_sum fun m hm => ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hev : Even (p - 1) := by rcases hp with ⟨t, rfl⟩; exact ⟨t, by omega⟩
    simp only [zero_add, Nat.choose_one_right, pow_one, hev.neg_one_pow, mul_one,
      Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_succ']
    exact dvd_mul_right _ _
  · have hge2 : 2 ≤ m + 1 := by omega
    simp only [Matrix.smul_apply, smul_eq_mul, smul_pow, Matrix.smul_mul]
    have hd : (p : ℤ) ^ (j + 1) ∣ ((p : ℤ) ^ j) ^ (m + 1) := by
      rw [← pow_mul]; exact pow_dvd_pow _ (by nlinarith)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

private lemma mat_pow_24_mod_eq_one {m : ℕ} (hm : m = 8 ∨ m = 3) (x : ZMod m) :
    (mk2 x 1 1 0) ^ 24 = 1 := by
  have hpow : ∀ M : M2 (ZMod m), M ^ 24 = ((M ^ 2) ^ 2 * M ^ 2) ^ 2 ^ 2 := by
    intro M; rw [← pow_mul, ← pow_add, ← pow_mul]; norm_num
  rw [hpow]
  rcases hm with rfl | rfl
  · fin_cases x <;> (simp only [sq, mk2_mul, mk2_one]; apply mk2_ext <;> decide)
  · fin_cases x <;> (simp only [sq, mk2_mul, mk2_one]; apply mk2_ext <;> decide)

private lemma T_pow_24_mod8 (A : ℤ) : MatCong 8 (T A ^ 24) 1 := by
  intro i j
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp ?_
  have h := congr_fun (congr_fun (T_map_pow (Int.castRingHom (ZMod 8)) A 24) i) j
  rw [mat_pow_24_mod_eq_one (Or.inl rfl)] at h
  simp only [Matrix.sub_apply, Int.cast_sub]
  have h' : ((T A ^ 24) i j : ZMod 8) = ((1 : M2 ℤ) i j : ZMod 8) := by
    fin_cases i <;> fin_cases j <;> simpa using h
  rw [h', sub_self]

private lemma T_pow_24_mod3 (A : ℤ) : MatCong 3 (T A ^ 24) 1 := by
  intro i j
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
  have h := congr_fun (congr_fun (T_map_pow (Int.castRingHom (ZMod 3)) A 24) i) j
  rw [mat_pow_24_mod_eq_one (Or.inr rfl)] at h
  simp only [Matrix.sub_apply, Int.cast_sub]
  have h' : ((T A ^ 24) i j : ZMod 3) = ((1 : M2 ℤ) i j : ZMod 3) := by
    fin_cases i <;> fin_cases j <;> simpa using h
  rw [h', sub_self]

private lemma infinite_of_strictMono {P : ℕ → Prop} (f : ℕ → ℕ)
    (hf : StrictMono f) (hP : ∀ k : ℕ, P (f k)) : {m : ℕ | P m}.Infinite :=
  Set.infinite_of_injective_forall_mem hf.injective hP

/-- Case 1: `Even n`, any `A`. Take `M k = 24 * 2^(n + k)`. -/
private lemma case_even_n (A : ℤ) {n : ℕ} (hn : Even n) :
    {m : ℕ | 0 < m ∧ m % 2 = n % 2 ∧ ((m + n : ℕ) : ℤ) ∣ u A m + u A n}.Infinite := by
  have h2pow : ∀ k : ℕ, MatCong ((2 : ℤ) ^ (k + 3)) (T A ^ (24 * 2 ^ k)) 1 := by
    intro k
    induction k with
    | zero => simpa using T_pow_24_mod8 A
    | succ k ih =>
      have : T A ^ (24 * 2 ^ (k + 1)) = (T A ^ (24 * 2 ^ k)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      rw [this, show k + 1 + 3 = (k + 3) + 1 by omega]
      exact mat_lift_two (by omega) ih
  have hM : ∀ k : ℕ, MatCong ((24 * 2 ^ k : ℕ) : ℤ) (T A ^ (24 * 2 ^ k)) 1 := fun k => by
    have h3 : MatCong 3 (T A ^ (24 * 2 ^ k)) 1 := by
      rw [pow_mul]; simpa [one_pow] using matCong_pow (T_pow_24_mod3 A) (2 ^ k)
    have h2 : MatCong ((2 ^ (k + 3) : ℕ) : ℤ) (T A ^ (24 * 2 ^ k)) 1 := by
      simpa [Nat.cast_pow] using h2pow k
    have hc := matCong_crt (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)) h3 h2
    have heq : 3 * 2 ^ (k + 3) = 24 * 2 ^ k := by ring
    rwa [heq] at hc
  let f : ℕ → ℕ := fun k => 24 * 2 ^ (n + k) - n
  have hgt : ∀ k : ℕ, n < 24 * 2 ^ (n + k) := fun k => by
    have : n < 2 ^ (n + k) := calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine infinite_of_strictMono f ?_ ?_
  · intro i j hij
    have : 2 ^ (n + i) < 2 ^ (n + j) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hi := hgt i; have hj := hgt j
    dsimp [f]; omega
  · intro k
    have hk := hgt k
    refine ⟨by dsimp [f]; omega, ?_, ?_⟩
    · rcases hn with ⟨t, ht⟩; dsimp [f]
      have h2 : 2 ∣ 24 * 2 ^ (n + k) := dvd_mul_of_dvd_left (by decide) _
      omega
    rw [show f k + n = 24 * 2 ^ (n + k) by dsimp [f]; omega]
    exact matCong_entry_of_pow_one A hn (by omega) (hM (n + k))

/-- Case 2: `Odd n`, `Even A`, `A ≥ 4`. Write `A = 2b`, pick odd prime `p ∣ b^2 + 1`. -/
private lemma case_odd_n_even_A {A : ℤ} (hA_even : Even A) (hA4 : 4 ≤ A)
    {n : ℕ} (hn : Odd n) :
    {m : ℕ | 0 < m ∧ m % 2 = n % 2 ∧ ((m + n : ℕ) : ℤ) ∣ u A m + u A n}.Infinite := by
  rcases hA_even with ⟨b, rfl⟩
  have hb2 : 2 ≤ b := by omega
  let S : ℕ := (b ^ 2 + 1).toNat
  have hS_eq : (S : ℤ) = b ^ 2 + 1 := Int.toNat_of_nonneg (by positivity)
  have hS_ge5 : 5 ≤ S := by
    have : (5 : ℤ) ≤ b ^ 2 + 1 := by nlinarith
    omega
  have hex_p : ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p : ℤ) ∣ b ^ 2 + 1 := by
    by_cases hodd : Odd S
    · let p := S.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ S := Nat.minFac_dvd S
      have hp_odd : Odd p := hp.odd_of_ne_two fun h2 => by
        have : 2 ∣ S := h2 ▸ hpd
        rcases hodd with ⟨t, ht⟩; omega
      exact ⟨p, hp, hp_odd, by rw [← hS_eq]; exact_mod_cast hpd⟩
    · have hS2 : 2 ∣ S := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd))
      let S' := S / 2
      have hS'_odd : Odd S' := by
        have hbmod : b % 2 = 1 := by
          by_contra h
          have : (2 : ℤ) ∣ b := ⟨b / 2, by omega⟩
          have h4 : (4 : ℤ) ∣ b ^ 2 :=
            dvd_trans (by norm_num : (4 : ℤ) ∣ 2 ^ 2) (pow_dvd_pow_of_dvd this 2)
          have h1 : (2 : ℤ) ∣ (S : ℤ) := by exact_mod_cast hS2
          rw [hS_eq] at h1; omega
        rcases (show ∃ c : ℤ, b = 2 * c + 1 from ⟨b / 2, by omega⟩) with ⟨c, hc⟩
        have hSval : (S : ℤ) = 2 * (2 * c ^ 2 + 2 * c + 1) := by rw [hS_eq, hc]; ring
        have hS'val : (S' : ℤ) = 2 * c ^ 2 + 2 * c + 1 := by
          have : (S : ℤ) = 2 * (S' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hS2).symm
          linarith
        exact Nat.odd_iff.mpr (by omega)
      have hS'_ge2 : 2 ≤ S' := by omega
      let p := S'.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ S' := Nat.minFac_dvd S'
      have hp_odd : Odd p := hp.odd_of_ne_two fun h2 => by
        have : 2 ∣ S' := h2 ▸ hpd
        rcases hS'_odd with ⟨t, ht⟩; omega
      have hpdS : p ∣ S := dvd_trans hpd (Nat.div_dvd_of_dvd hS2)
      exact ⟨p, hp, hp_odd, by rw [← hS_eq]; exact_mod_cast hpdS⟩
  rcases hex_p with ⟨p, hp, hp_odd, hpd⟩
  have hbase_p : MatCong (p : ℤ) (T (b + b) ^ (2 * p)) (-1) := by
    have : Fact p.Prime := ⟨hp⟩
    let c : ZMod p := (b : ZMod p)
    have hc2 : c ^ 2 = -1 := by
      have h0 : ((b ^ 2 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      push_cast at h0
      linear_combination h0
    let M : M2 (ZMod p) := mk2 (c + c) 1 1 0
    let N : M2 (ZMod p) := mk2 c 1 1 (-c)
    have hMN : M = c • (1 : M2 (ZMod p)) + N := by
      rw [mk2_one, mk2_smul, mk2_add]; apply mk2_ext <;> simp [M, N]
    have hN2 : N ^ 2 = 0 := by
      rw [sq, mk2_mul, mk2_zero]; apply mk2_ext <;> simp [N] <;> linear_combination hc2
    have hcomm : Commute N (c • (1 : M2 (ZMod p))) := by
      simp [Commute, SemiconjBy]
    have hMp : M ^ p = c • (1 : M2 (ZMod p)) := by
      rw [hMN, add_comm, hcomm.add_pow, Finset.sum_range_succ']
      have hsum0 : ∑ k ∈ Finset.range p,
          (N ^ (k + 1) * (c • (1 : M2 (ZMod p))) ^ (p - (k + 1))) *
            (p.choose (k + 1) : M2 (ZMod p)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k = 0
        · subst hk0
          have : (p : M2 (ZMod p)) = 0 := by
            apply mk2_ext <;> simp [ZMod.natCast_self]
          simp [this]
        · have hNk : N ^ (k + 1) = 0 := by
            rw [show k + 1 = 2 + (k - 1) by omega, pow_add, hN2, zero_mul]
          simp [hNk]
      rw [hsum0, zero_add]
      simp [smul_pow, ZMod.pow_card]
    have hM2p : M ^ (2 * p) = -1 := by
      rw [mul_comm, pow_mul, hMp, sq, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, smul_smul, ← sq, hc2, neg_one_smul]
    intro i j
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    have h := congr_fun (congr_fun (T_map_pow (Int.castRingHom (ZMod p)) (b + b) (2 * p)) i) j
    have hM_eq : mk2 ((Int.castRingHom (ZMod p)) (b + b)) 1 1 0 = M := by
      apply mk2_ext <;> simp [M, c]
    rw [hM_eq, hM2p] at h
    fin_cases i <;> fin_cases j <;> simpa using sub_eq_zero.mpr h
  have hpow_p : ∀ k : ℕ, MatCong ((p : ℤ) ^ (k + 1)) (T (b + b) ^ (2 * p ^ (k + 1))) (-1) := by
    intro k
    induction k with
    | zero => simpa using hbase_p
    | succ k ih =>
      rw [show 2 * p ^ (k + 2) = (2 * p ^ (k + 1)) * p by ring, pow_mul]
      exact mat_lift_odd_neg_one hp_odd (by omega) ih
  have hmod2 : ∀ k : ℕ, MatCong 2 (T (b + b) ^ (2 * p ^ (k + 1))) (-1) := by
    intro k
    have hT2 : MatCong 2 (T (b + b) ^ 2) (-1) := by
      rw [sq, T, mk2_mul, mk2_neg_one]
      intro i j; fin_cases i <;> fin_cases j <;> simp
      · exact ⟨2 * b * b + 1, by ring⟩
      · exact ⟨b, by ring⟩
      · exact ⟨b, by ring⟩
    rw [pow_mul]
    have h := matCong_pow hT2 (p ^ (k + 1))
    simpa [hp_odd.pow.neg_one_pow] using h
  let f : ℕ → ℕ := fun k => 2 * p ^ (n + k + 1) - n
  have hgt : ∀ k : ℕ, n < 2 * p ^ (n + k + 1) := fun k => by
    have : n < p ^ (n + k + 1) := calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
      _ ≤ p ^ (n + k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  refine infinite_of_strictMono f ?_ ?_
  · intro i j hij
    have : p ^ (n + i + 1) < p ^ (n + j + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hi := hgt i; have hj := hgt j
    dsimp [f]; omega
  · intro k
    have hk := hgt k
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
    rw [show f k + n = 2 * p ^ (n + k + 1) by dsimp [f]; omega]
    have hcop : Nat.Coprime 2 (p ^ (n + k + 1)) :=
      Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        rcases hp_odd with ⟨t, ht⟩; omega)
    have hc := matCong_crt hcop (hmod2 (n + k))
      (by simpa [Nat.cast_pow] using hpow_p (n + k))
    exact matCong_entry_of_pow_neg_one (b + b) hn (by omega) hc

/-- Helper: every odd `A` not divisible by `3` has an odd prime `p ≡ 2 [mod 3]` dividing `A^2 + 4`. -/
private lemma exists_prime_mod3_eq2 {A : ℤ} (hA_odd : Odd A) (hA3 : ¬ (3 : ℤ) ∣ A) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ (p : ℤ) ∣ A ^ 2 + 4 := by
  let S : ℕ := (A ^ 2 + 4).toNat
  have hS_eq : (S : ℤ) = A ^ 2 + 4 := Int.toNat_of_nonneg (by positivity)
  have hS_mod3 : S % 3 = 2 := by
    have hAmod : A % 3 = 1 ∨ A % 3 = 2 := by omega
    have hmod : (A ^ 2 + 4) % 3 = 2 := by
      rcases hAmod with h | h <;> rw [show A = 3 * (A / 3) + A % 3 by omega, h] <;>
        ring_nf <;> omega
    omega
  have hS_odd : Odd S := by
    rcases hA_odd with ⟨t, rfl⟩
    have : (S : ℤ) = 2 * (2 * t ^ 2 + 2 * t + 2) + 1 := by rw [hS_eq]; ring
    exact Nat.odd_iff.mpr (by omega)
  have aux : ∀ m : ℕ, Odd m → m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmo hm3
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := fun h2 => by
        have : 2 ∣ m := h2 ▸ hpd
        rcases hmo with ⟨t, ht⟩; omega
      have hp3_ne : p % 3 ≠ 0 := fun h0 => by
        have : 3 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpd
        omega
      by_cases hpm : p % 3 = 2
      · exact ⟨p, hp, hp2, hpm, hpd⟩
      · have hp1 : p % 3 = 1 := by omega
        let m' := m / p
        have hmul : p * m' = m := Nat.mul_div_cancel' hpd
        have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
        have hm'_odd : Odd m' := by
          by_contra h
          have : 2 ∣ m := dvd_trans
            (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)))
            (Nat.div_dvd_of_dvd hpd)
          rcases hmo with ⟨t, ht⟩; omega
        have hm'_mod3 : m' % 3 = 2 := by
          have := congr_arg (· % 3) hmul
          rw [Nat.mul_mod, hp1, one_mul] at this
          omega
        rcases ih m' hm'_lt hm'_odd hm'_mod3 with ⟨q, hq, hq2, hq3, hqd⟩
        exact ⟨q, hq, hq2, hq3, dvd_trans hqd (Nat.div_dvd_of_dvd hpd)⟩
  rcases aux S hS_odd hS_mod3 with ⟨p, hp, hp2, hp3, hpd⟩
  exact ⟨p, hp, hp2, hp3, by rw [← hS_eq]; exact_mod_cast hpd⟩

/-- Case 3a: `Odd n`, `Odd A`, `3 ∤ A`, `3 ∤ n`. -/
private lemma case_odd_odd_n_not3 {A : ℤ} (hA_odd : Odd A) (hA3 : ¬ (3 : ℤ) ∣ A)
    {n : ℕ} (hn : Odd n) (hn3 : ¬ 3 ∣ n) :
    {m : ℕ | 0 < m ∧ m % 2 = n % 2 ∧ ((m + n : ℕ) : ℤ) ∣ u A m + u A n}.Infinite := by
  rcases exists_prime_mod3_eq2 hA_odd hA3 with ⟨p, hp, hp2, hp3, hpd⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_dvd_up : (p : ℤ) ∣ u A p := by
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := fun h => hp2 (by
      have := (ZMod.natCast_eq_zero_iff 2 p).mp h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    let c : ZMod p := (A : ZMod p) * (2 : ZMod p)⁻¹
    have h2c : (2 : ZMod p) * c = (A : ZMod p) := by
      dsimp [c]; rw [mul_comm (2 : ZMod p), mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    have hc2 : c ^ 2 + 1 = 0 := by
      have h0 : ((A ^ 2 + 4 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      push_cast at h0
      have h4ne : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
      have hcalc : (4 : ZMod p) * (c ^ 2 + 1) = 0 := by
        calc (4 : ZMod p) * (c ^ 2 + 1) = (2 * c) ^ 2 + 4 := by ring
          _ = (A : ZMod p) ^ 2 + 4 := by rw [h2c]
          _ = 0 := h0
      exact (mul_eq_zero.mp hcalc).resolve_left h4ne
    let M : M2 (ZMod p) := mk2 (A : ZMod p) 1 1 0
    let N : M2 (ZMod p) := mk2 c 1 1 (-c)
    have hMN : M = c • (1 : M2 (ZMod p)) + N := by
      rw [mk2_one, mk2_smul, mk2_add]; apply mk2_ext <;> simp [M, N, ← h2c, two_mul]
    have hN2 : N ^ 2 = 0 := by
      rw [sq, mk2_mul, mk2_zero]; apply mk2_ext <;> simp [N] <;> linear_combination hc2
    have hcomm : Commute N (c • (1 : M2 (ZMod p))) := by
      simp [Commute, SemiconjBy]
    have hMp : M ^ p = c • (1 : M2 (ZMod p)) := by
      rw [hMN, add_comm, hcomm.add_pow, Finset.sum_range_succ']
      have hsum0 : ∑ k ∈ Finset.range p,
          (N ^ (k + 1) * (c • (1 : M2 (ZMod p))) ^ (p - (k + 1))) *
            (p.choose (k + 1) : M2 (ZMod p)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k = 0
        · subst hk0
          have : (p : M2 (ZMod p)) = 0 := by
            apply mk2_ext <;> simp [ZMod.natCast_self]
          simp [this]
        · have hNk : N ^ (k + 1) = 0 := by
            rw [show k + 1 = 2 + (k - 1) by omega, pow_add, hN2, zero_mul]
          simp [hNk]
      rw [hsum0, zero_add]
      simp [smul_pow, ZMod.pow_card]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    have h := congr_fun (congr_fun (T_map_pow (Int.castRingHom (ZMod p)) A p) 0) 1
    have hM_eq : mk2 ((Int.castRingHom (ZMod p)) A) 1 1 0 = M := rfl
    rw [hM_eq, hMp] at h
    simpa [T_pow_01] using h
  let r : ℕ := if n % 3 = 1 then 0 else 1
  have hr_mod : p ^ r % 3 = n % 3 := by
    have hn12 : n % 3 = 1 ∨ n % 3 = 2 := by
      have : n % 3 ≠ 0 := fun h0 => hn3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    dsimp [r]; split_ifs with h1 <;> [simp [h1]; (rw [pow_one, hp3]; omega)]
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod, hp3]
  let f : ℕ → ℕ := fun k => 2 * p ^ (2 * (n + k) + r) - n
  have hgt : ∀ k : ℕ, n < p ^ (2 * (n + k) + r) := fun k => by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
      _ < p ^ (2 * (n + k) + r) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  refine infinite_of_strictMono f ?_ ?_
  · intro i j hij
    have : p ^ (2 * (n + i) + r) < p ^ (2 * (n + j) + r) :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hi := hgt i; have hj := hgt j
    dsimp [f]; omega
  · intro k
    have hk := hgt k
    let t := 2 * (n + k) + r
    let K := p ^ t
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
    rw [show f k + n = 2 * K by dsimp [f, K, t]; omega,
        show f k = 2 * K - n from rfl,
        sum_eq_u_v A hp_odd.pow hn (le_of_lt hk)]
    have hu : (K : ℤ) ∣ u A K := by
      have ht1 : 1 ≤ t := by
        have hpos : 0 < n := by rcases hn with ⟨s, rfl⟩; omega
        omega
      have h := lucas_lte A hp.pos hp.pos hp_dvd_up (t - 1)
      have hK_eq : p * p ^ (t - 1) = K := by
        dsimp [K]; rw [← pow_succ', Nat.sub_add_cancel ht1]
      rw [hK_eq, Nat.sub_add_cancel ht1] at h
      have : (K : ℤ) = (p : ℤ) ^ t := Nat.cast_pow p t
      rw [this]; exact h
    have hK_mod3 : K % 3 = n % 3 := by
      dsimp [K, t]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2_mod3, one_pow,
          show 1 % 3 = 1 by norm_num, one_mul, Nat.mod_mod, hr_mod]
    have hv : (2 : ℤ) ∣ v A (K - n) := v_mod2_dvd_of_three_dvd A hA_odd (K - n)
      (Nat.dvd_of_mod_eq_zero (by omega))
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℤ) (K : ℤ)]
    exact mul_dvd_mul hu hv

/-- Case 3b: `Odd n`, `Odd A`, `3 ∤ A`, `3 ∣ n`. Take `K = 2 * 3^(n + k + 1)`. -/
private lemma case_odd_odd_n_3 {A : ℤ} (hA_odd : Odd A) (hA3 : ¬ (3 : ℤ) ∣ A)
    {n : ℕ} (hn : Odd n) (hn3 : 3 ∣ n) :
    {m : ℕ | 0 < m ∧ m % 2 = n % 2 ∧ ((m + n : ℕ) : ℤ) ∣ u A m + u A n}.Infinite := by
  have hv2_3 : (3 : ℤ) ∣ v A 2 := by
    simp only [v]
    have hmod : A % 3 = 1 ∨ A % 3 = 2 := by
      have : A % 3 ≠ 0 := fun h0 => hA3 ⟨A / 3, by omega⟩
      omega
    rcases hmod with h | h <;> exact ⟨(A * A + 2) / 3, by
      rw [show A = 3 * (A / 3) + A % 3 by omega, h]; ring_nf; omega⟩
  let f : ℕ → ℕ := fun k => 4 * 3 ^ (n + k + 1) - n
  have hgt : ∀ k : ℕ, n < 2 * 3 ^ (n + k + 1) := fun k => by
    have : n < 3 ^ (n + k + 1) := calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 3 ^ n := Nat.pow_le_pow_left (by omega) n
      _ ≤ 3 ^ (n + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine infinite_of_strictMono f ?_ ?_
  · intro i j hij
    have : 3 ^ (n + i + 1) < 3 ^ (n + j + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hi := hgt i; have hj := hgt j
    dsimp [f]; omega
  · intro k
    have hk := hgt k
    let t := n + k + 1
    let K := 2 * 3 ^ t
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
    rw [show f k + n = 4 * 3 ^ t by dsimp [f, t]; omega,
        show f k = 2 * K - n by dsimp [f, K, t]; omega,
        sum_eq_v_u A (even_two_mul _) hn (le_of_lt hk)]
    have hv3 : (3 : ℤ) ^ t ∣ v A K :=
      dvd_trans (pow_dvd_pow _ (by omega)) (v_three_pow_dvd A even_two hv2_3 t)
    have hv2 : (2 : ℤ) ∣ v A K := v_mod2_dvd_of_three_dvd A hA_odd K
      (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2)
    have hv : ((2 * 3 ^ t : ℕ) : ℤ) ∣ v A K := by
      have hcop : IsCoprime ((2 : ℕ) : ℤ) (((3 ^ t : ℕ) : ℤ)) :=
        Int.isCoprime_iff_nat_coprime.mpr (by
          simpa using Nat.Coprime.pow_right t (by decide : Nat.Coprime 2 3))
      rw [Nat.cast_mul]
      exact hcop.mul_dvd (by simpa using hv2) (by simpa [Nat.cast_pow] using hv3)
    have hu2 : (2 : ℤ) ∣ u A (K - n) := u_mod2_dvd_of_three_dvd A hA_odd (K - n)
      (Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2) hn3)
    have heq : ((4 * 3 ^ t : ℕ) : ℤ) = ((2 * 3 ^ t : ℕ) : ℤ) * 2 := by push_cast; ring
    rw [heq]
    exact mul_dvd_mul hv hu2

/-- Helper to certify `1873724873 ∣ u 2 73` via 7 matrix squarings over `ZMod q`. -/
private lemma u2_73_dvd : (1873724873 : ℤ) ∣ u 2 73 := by
  let q : ℕ := 1873724873
  let M : M2 (ZMod q) := mk2 2 1 1 0
  have h1 : M ^ 1 = mk2 2 1 1 0 := pow_one M
  have h2 : M ^ 2 = mk2 5 2 2 1 := by
    rw [sq, mk2_mul]; apply mk2_ext <;> norm_num
  have h4 : M ^ 4 = mk2 29 12 12 5 := by
    rw [show M ^ 4 = M ^ 2 * M ^ 2 by rw [← pow_add], h2, mk2_mul]; apply mk2_ext <;> norm_num
  have h8 : M ^ 8 = mk2 985 408 408 169 := by
    rw [show M ^ 8 = M ^ 4 * M ^ 4 by rw [← pow_add], h4, mk2_mul]; apply mk2_ext <;> norm_num
  have h9 : M ^ 9 = mk2 2378 985 985 408 := by
    rw [show M ^ 9 = M ^ 8 * M ^ 1 by rw [← pow_add], h8, h1, mk2_mul]; apply mk2_ext <;> norm_num
  have h16 : M ^ 16 = mk2 1136689 470832 470832 195025 := by
    rw [show M ^ 16 = M ^ 8 * M ^ 8 by rw [← pow_add], h8, mk2_mul]; apply mk2_ext <;> norm_num
  have h32 : M ^ 32 = mk2 1513744654945 627013566048 627013566048 259717522849 := by
    rw [show M ^ 32 = M ^ 16 * M ^ 16 by rw [← pow_add], h16, mk2_mul]; apply mk2_ext <;> norm_num
  have h64 : M ^ 64 = mk2
      ((1513744654945 : ZMod q) ^ 2 + (627013566048 : ZMod q) ^ 2)
      ((1513744654945 : ZMod q) * 627013566048 + (627013566048 : ZMod q) * 259717522849)
      ((1513744654945 : ZMod q) * 627013566048 + (627013566048 : ZMod q) * 259717522849)
      ((627013566048 : ZMod q) ^ 2 + (259717522849 : ZMod q) ^ 2) := by
    rw [show M ^ 64 = M ^ 32 * M ^ 32 by rw [← pow_add], h32, mk2_mul]; apply mk2_ext <;> ring
  have h73_01 : (M ^ 73) 0 1 = 0 := by
    rw [show M ^ 73 = M ^ 64 * M ^ 9 by rw [← pow_add], h64, h9, mk2_mul, mk2_01]
    have hraw : ((1513744654945 : ℤ) ^ 2 + 627013566048 ^ 2) * 985 +
        (1513744654945 * 627013566048 + 627013566048 * 259717522849) * 408 =
        (q : ℤ) * 1653385841290367057 := by norm_num [q]
    have hcast : (((((1513744654945 : ℤ) ^ 2 + 627013566048 ^ 2) * 985 +
        (1513744654945 * 627013566048 + 627013566048 * 259717522849) * 408) : ℤ) : ZMod q) = 0 := by
      rw [hraw]; push_cast; rw [ZMod.natCast_self, zero_mul]
    push_cast at hcast
    exact hcast
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
  have h := congr_fun (congr_fun (T_map_pow (Int.castRingHom (ZMod q)) 2 73) 0) 1
  have hM_eq : mk2 ((Int.castRingHom (ZMod q)) 2) 1 1 0 = M := rfl
  rw [hM_eq, h73_01] at h
  simpa [T_pow_01] using h

private lemma v2_18_dvd : (146 : ℤ) ∣ v 2 18 := by
  have h : v 2 18 = 7761798 := by decide
  rw [h]; norm_num

/-- Case 4: `Odd n`, `A = 2` (Pell sequence `u 2`, `v 2`). -/
private lemma case_A_eq_two {n : ℕ} (hn : Odd n) :
    {m : ℕ | 0 < m ∧ m % 2 = n % 2 ∧ ((m + n : ℕ) : ℤ) ∣ u 2 m + u 2 n}.Infinite := by
  by_cases h1 : n % 4 = 1
  · have hu3 : (5 : ℤ) ∣ u 2 3 := by decide
    have hv2 : (6 : ℤ) ∣ v 2 2 := by decide
    let f : ℕ → ℕ := fun k => 6 * 5 ^ (n + k) - n
    have hgt : ∀ k : ℕ, n < 3 * 5 ^ (n + k) := fun k => by
      have : n < 5 ^ (n + k) := calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 5 ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ 5 ^ (n + k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    refine infinite_of_strictMono f ?_ ?_
    · intro i j hij
      have : 5 ^ (n + i) < 5 ^ (n + j) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hi := hgt i; have hj := hgt j
      dsimp [f]; omega
    · intro k
      have hk := hgt k
      let K := 3 * 5 ^ (n + k)
      have hK_odd : Odd K := (by decide : Odd 3).mul (by decide : Odd 5).pow
      refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
      rw [show f k + n = 2 * K by dsimp [f, K]; omega,
          show f k = 2 * K - n by dsimp [f, K]; omega,
          sum_eq_u_v 2 hK_odd hn (le_of_lt hk)]
      have hu : (5 : ℤ) ^ (n + k) ∣ u 2 K :=
        dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
          (lucas_lte 2 (by decide : 1 ≤ 3) (by decide : 1 ≤ 5) hu3 (n + k))
      have hK_mod4 : K % 4 = 3 := by
        dsimp [K]
        have h5 : 5 ^ (n + k) % 4 = 1 := by rw [Nat.pow_mod]; simp
        rw [Nat.mul_mod, h5]
      have hsub : ∃ t : ℕ, K - n = (2 * t + 1) * 2 := ⟨(K - n - 2) / 4, by
        have : (K - n) % 4 = 2 := by omega
        omega⟩
      rcases hsub with ⟨t, ht⟩
      have hv : (6 : ℤ) ∣ v 2 (K - n) := by
        rw [ht]; exact dvd_trans hv2 (v_dvd_v_odd_mul 2 2 t)
      have heq : ((2 * K : ℕ) : ℤ) = (5 : ℤ) ^ (n + k) * 6 := by dsimp [K]; push_cast; ring
      rw [heq]
      exact mul_dvd_mul hu hv
  · by_cases h2 : n % 12 = 3
    · have hu9 : (5 : ℤ) ∣ u 2 9 := by decide
      have hv6 : (18 : ℤ) ∣ v 2 6 := by decide
      let f : ℕ → ℕ := fun k => 18 * 5 ^ (n + k) - n
      have hgt : ∀ k : ℕ, n < 9 * 5 ^ (n + k) := fun k => by
        have : n < 5 ^ (n + k) := calc n < 2 ^ n := Nat.lt_two_pow_self
          _ ≤ 5 ^ n := Nat.pow_le_pow_left (by omega) n
          _ ≤ 5 ^ (n + k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      refine infinite_of_strictMono f ?_ ?_
      · intro i j hij
        have : 5 ^ (n + i) < 5 ^ (n + j) := Nat.pow_lt_pow_right (by omega) (by omega)
        have hi := hgt i; have hj := hgt j
        dsimp [f]; omega
      · intro k
        have hk := hgt k
        let K := 9 * 5 ^ (n + k)
        have hK_odd : Odd K := (by decide : Odd 9).mul (by decide : Odd 5).pow
        refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
        rw [show f k + n = 2 * K by dsimp [f, K]; omega,
            show f k = 2 * K - n by dsimp [f, K]; omega,
            sum_eq_u_v 2 hK_odd hn (le_of_lt hk)]
        have hu : (5 : ℤ) ^ (n + k) ∣ u 2 K :=
          dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
            (lucas_lte 2 (by decide : 1 ≤ 9) (by decide : 1 ≤ 5) hu9 (n + k))
        have hK_mod12 : K % 12 = 9 := by
          dsimp [K]
          have h5 : ∀ e : ℕ, 9 * 5 ^ e % 12 = 9 := fun e => by
            induction e with
            | zero => norm_num
            | succ e ihe => rw [pow_succ, ← mul_assoc, Nat.mul_mod, ihe]
          exact h5 (n + k)
        have hsub : ∃ t : ℕ, K - n = (2 * t + 1) * 6 := ⟨(K - n - 6) / 12, by
          have : (K - n) % 12 = 6 := by omega
          omega⟩
        rcases hsub with ⟨t, ht⟩
        have hv : (18 : ℤ) ∣ v 2 (K - n) := by
          rw [ht]; exact dvd_trans hv6 (v_dvd_v_odd_mul 2 6 t)
        have heq : ((2 * K : ℕ) : ℤ) = (5 : ℤ) ^ (n + k) * 18 := by dsimp [K]; push_cast; ring
        rw [heq]
        exact mul_dvd_mul hu hv
    · have hn4 : n % 4 = 3 := by
        have : n % 2 = 1 := Nat.odd_iff.mp hn
        omega
      have hn3 : n % 3 ≠ 0 := by omega
      let q : ℕ := 1873724873
      have hq_odd : Odd q := by decide
      have hq_mod4 : q % 4 = 1 := by decide
      have hq6_mod9 : q ^ 6 % 9 = 1 := by norm_num [q]
      have hex_r : ∃ r : ℕ, q ^ r % 9 = n % 9 := by
        have hcases : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨
            n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
        rcases hcases with h | h | h | h | h | h
        · exact ⟨0, by rw [h]; norm_num [q]⟩
        · exact ⟨5, by rw [h]; norm_num [q]⟩
        · exact ⟨4, by rw [h]; norm_num [q]⟩
        · exact ⟨1, by rw [h]; norm_num [q]⟩
        · exact ⟨2, by rw [h]; norm_num [q]⟩
        · exact ⟨3, by rw [h]; norm_num [q]⟩
      rcases hex_r with ⟨r, hr⟩
      let f : ℕ → ℕ := fun k => 2 * 73 * q ^ (6 * (n + k) + r) - n
      have hgt : ∀ k : ℕ, n < 73 * q ^ (6 * (n + k) + r) := fun k => by
        have : n < q ^ (6 * (n + k) + r) := calc n < 2 ^ n := Nat.lt_two_pow_self
          _ ≤ q ^ n := Nat.pow_le_pow_left (by decide : 2 ≤ q) n
          _ ≤ q ^ (6 * (n + k) + r) := Nat.pow_le_pow_right (by decide : 0 < q) (by omega)
        omega
      refine infinite_of_strictMono f ?_ ?_
      · intro i j hij
        have : q ^ (6 * (n + i) + r) < q ^ (6 * (n + j) + r) :=
          Nat.pow_lt_pow_right (by decide : 1 < q) (by omega)
        have hi := hgt i; have hj := hgt j
        dsimp [f]; omega
      · intro k
        have hk := hgt k
        let t := 6 * (n + k) + r
        let K := 73 * q ^ t
        have hK_odd : Odd K := (by decide : Odd 73).mul hq_odd.pow
        refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
        rw [show f k + n = 2 * K by dsimp [f, K, t]; omega,
            show f k = 2 * K - n by dsimp [f, K, t]; omega,
            sum_eq_u_v 2 hK_odd hn (le_of_lt hk)]
        have hu : (q : ℤ) ^ t ∣ u 2 K :=
          dvd_trans (pow_dvd_pow _ (by omega)) (lucas_lte 2 (by omega) (by decide : 1 ≤ q) u2_73_dvd t)
        have hK_mod4 : K % 4 = 1 := by
          dsimp [K]
          rw [Nat.mul_mod, Nat.pow_mod, hq_mod4, one_pow]; norm_num
        have hK_mod9 : K % 9 = n % 9 := by
          dsimp [K, t]
          rw [Nat.mul_mod, show 73 % 9 = 1 by norm_num, one_mul, Nat.mod_mod,
              pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod (q ^ 6), hq6_mod9, one_pow,
              show 1 % 9 = 1 by norm_num, one_mul, Nat.mod_mod, hr]
        have hK_mod36 : (K - n) % 36 = 18 := by
          have hle : n ≤ K := le_of_lt hk
          have h4' : (K - n) % 4 = 2 := by omega
          have h9' : (K - n) % 9 = 0 := by omega
          omega
        have hsub : ∃ s : ℕ, K - n = (2 * s + 1) * 18 := ⟨(K - n - 18) / 36, by omega⟩
        rcases hsub with ⟨s, hs⟩
        have hv : (146 : ℤ) ∣ v 2 (K - n) := by
          rw [hs]; exact dvd_trans v2_18_dvd (v_dvd_v_odd_mul 2 18 s)
        have heq : ((2 * K : ℕ) : ℤ) = (q : ℤ) ^ t * 146 := by dsimp [K]; push_cast; ring
        rw [heq]
        exact mul_dvd_mul hu hv

/-- Full proof for `A > 0` with `m ≡ n [mod 2]`. -/
private lemma main_pos_A {A : ℤ} (hA_pos : 0 < A) (hA3 : ¬ A ≡ 3 [ZMOD 6])
    {n : ℕ} (_hn_pos : 0 < n) :
    {m : ℕ | 0 < m ∧ m % 2 = n % 2 ∧ ((m + n : ℕ) : ℤ) ∣ u A m + u A n}.Infinite := by
  by_cases hn_ev : Even n
  · exact case_even_n A hn_ev
  · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_ev
    by_cases hA_ev : Even A
    · by_cases hA2 : A = 2
      · subst hA2; exact case_A_eq_two hn_odd
      · have hA4 : 4 ≤ A := by rcases hA_ev with ⟨b, rfl⟩; omega
        exact case_odd_n_even_A hA_ev hA4 hn_odd
    · have hA_odd : Odd A := Int.not_even_iff_odd.mp hA_ev
      have hA_not3 : ¬ (3 : ℤ) ∣ A := fun ⟨t, ht⟩ => hA3 (by
        rw [Int.ModEq]; rcases hA_odd with ⟨s, hs⟩; omega)
      by_cases hn3 : 3 ∣ n
      · exact case_odd_odd_n_3 hA_odd hA_not3 hn_odd hn3
      · exact case_odd_odd_n_not3 hA_odd hA_not3 hn_odd hn3

end OMA.P_oeis_a247937_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a247937_c2.main := by
  intro A hA0 hA3 n hn
  open OMA.S_oeis_a247937_c2 OMA.P_oeis_a247937_c2 in
  by_cases hpos : 0 < A
  · exact (main_pos_A hpos hA3 hn).mono fun m hm => ⟨hm.1, hm.2.2⟩
  · have hpos' : 0 < -A := by omega
    have hA3' : ¬ -A ≡ 3 [ZMOD 6] := fun h => hA3 (by rw [Int.ModEq] at h ⊢; omega)
    refine (main_pos_A hpos' hA3' hn).mono fun m hm => ⟨hm.1, ?_⟩
    have hneg_eq : u A m + u A n = (-1 : ℤ) ^ (n + 1) * (u (-A) m + u (-A) n) := by
      have hm_eq := u_neg (-A) m
      have hn_eq := u_neg (-A) n
      rw [neg_neg] at hm_eq hn_eq
      rw [hm_eq, hn_eq]
      have hpow : (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ (n + 1) := by
        have hpar : m % 2 = n % 2 := hm.2.1
        rw [← Nat.div_add_mod (m + 1) 2, ← Nat.div_add_mod (n + 1) 2,
            pow_add, pow_add, pow_mul, pow_mul]
        norm_num
        rw [show (m + 1) % 2 = (n + 1) % 2 by omega]
      rw [hpow, mul_add]
    rw [hneg_eq]
    exact dvd_mul_of_dvd_right hm.2.2 _
