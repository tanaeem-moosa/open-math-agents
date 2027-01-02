import OMAStatements.S_mo_454742_c2

-- Proof of mo-454742-c2: Sharp upper bound on finite complex affine quadratic intersections.
-- Part 1: Evaluation spaces E1 <= E2, finrank V2 = (n+2).choose 2.
-- Part 2: E1 = E2 implies |Z| <= r (Lagrange interpolation).
-- Part 3: E1 < E2 reduces to affine dimension d <= min n (r - 2).
-- Part 4: Sharp bound |Z| <= r for r <= 4 (companion resultant in C[X, Y]).
-- Part 5: General elimination |Z| <= D^(2^(s-1)) via Newton-basis companion resultant.
-- Credit: @tanaeem-moosa

namespace OMA.P_mo_454742_c2

open OMA.S_mo_454742_c2 MvPolynomial Finset Submodule

/-! ## Helper: Arithmetic bounds -/

private lemma bound_mono {a b : ℕ} (hab : a ≤ b) : bound a ≤ bound b := by
  unfold bound
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0 <;> simp [hb, Nat.one_le_pow]
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

private lemma nat_le_two_pow_two_pow (k : ℕ) : k + 3 ≤ 2 ^ (2 ^ (k + 1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 2 ^ (2 ^ (k + 2)) = (2 ^ (2 ^ (k + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [h1]
    nlinarith

private lemma choose_two_le_bound {n : ℕ} (hn : 3 ≤ n) : n * (n + 1) / 2 ≤ bound n := by
  unfold bound
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  clear hne
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  clear hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 2 ^ (2 ^ (k + 3)) = (2 ^ (2 ^ (k + 2))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    simp only [show k + 1 + 3 - 1 = k + 3 by omega,
               show k + 3 - 1 = k + 2 by omega] at ih ⊢
    rw [h1]
    have hge : 16 ≤ 2 ^ (2 ^ (k + 2)) := by
      calc (16 : ℕ) = 2 ^ (2 ^ 2) := by norm_num
        _ ≤ 2 ^ (2 ^ (k + 2)) := Nat.pow_le_pow_right (by omega)
            (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : (k + 4) * (k + 5) ≤ (k + 3) * (k + 4) + 2 * (k + 4) := by ring_nf; omega
    have hdiv : (k + 4) * (k + 5) / 2 ≤ (k + 3) * (k + 4) / 2 + (k + 4) := by
      calc (k + 4) * (k + 5) / 2 ≤ ((k + 3) * (k + 4) + 2 * (k + 4)) / 2 :=
            Nat.div_le_div_right hmul
        _ = (k + 3) * (k + 4) / 2 + (k + 4) := by
            rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have hlow : (k + 3) * (k + 4) / 2 + (k + 4) ≤ 2 ^ (2 ^ (k + 2)) + 2 ^ (2 ^ (k + 2)) := by
      have hk : k + 4 ≤ 2 ^ (2 ^ (k + 2)) := by
        have h2 : 2 * (k + 4) ≤ (k + 3) * (k + 4) := by nlinarith
        have h3 : k + 4 ≤ (k + 3) * (k + 4) / 2 :=
          Nat.le_div_iff_mul_le (by omega : 0 < 2) |>.mpr (by nlinarith)
        exact le_trans h3 ih
      have hih_le := ih
      have hmul_pos : 0 ≤ (k + 3) * (k + 4) / 2 := Nat.zero_le _
      exact Nat.add_le_add ih hk
    calc (k + 4) * (k + 5) / 2 ≤ 2 ^ (2 ^ (k + 2)) + 2 ^ (2 ^ (k + 2)) := le_trans hdiv hlow
      _ ≤ (2 ^ (2 ^ (k + 2))) ^ 2 := by nlinarith

private lemma r_le_bound_min {n m : ℕ} (hnm : n < m)
    (hr5 : 5 ≤ (n + 2).choose 2 - m) :
    (n + 2).choose 2 - m ≤ bound (min n ((n + 2).choose 2 - m - 2)) := by
  set r := (n + 2).choose 2 - m
  have hch : (n + 2).choose 2 = (n + 2) * (n + 1) / 2 := Nat.choose_two_right (n + 2)
  have hrmax : r ≤ n * (n + 1) / 2 := by
    have h1 : (n + 2) * (n + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    have h2 : (n + 2) * (n + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega
  have hn3 : 3 ≤ n := by
    by_contra h
    interval_cases n <;> omega
  by_cases hle : n ≤ r - 2
  · rw [min_eq_left hle]
    exact le_trans hrmax (choose_two_le_bound hn3)
  · rw [min_eq_right (by omega)]
    unfold bound
    have hne : r - 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases h5 : r = 5
    · rw [h5]; norm_num
    · have h' := nat_le_two_pow_two_pow (r - 5)
      have hsq : 2 ^ (2 ^ (r - 2 - 1)) = (2 ^ (2 ^ (r - 5 + 1))) ^ 2 := by
        rw [← pow_mul, ← pow_succ]; congr 2; omega
      rw [hsq]
      have hr6 : 6 ≤ r := by omega
      have hge1 : r ≤ 2 * (r - 5 + 3) := by omega
      have hge2 : 4 ≤ 2 ^ (2 ^ (r - 5 + 1)) := le_trans (by omega : 4 ≤ r - 5 + 3) h'
      nlinarith

/-! ## Helper: Degree spaces `V_k` and `finrank ℂ V_2 = (n+2).choose 2` -/

private def degLE (n k : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {p | p.totalDegree ≤ k}
  zero_mem' := by simp
  add_mem' ha hb := le_trans (totalDegree_add _ _) (max_le ha hb)
  smul_mem' c p hp := le_trans (totalDegree_smul_le c p) hp

private noncomputable def deg2Finset (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  let s0 : Finset (Fin n →₀ ℕ) := {0}
  let s1 : Finset (Fin n →₀ ℕ) := univ.image (fun i : Fin n => Finsupp.single i 1)
  let s2p : Finset (Fin n →₀ ℕ) := univ.image (fun i : Fin n => Finsupp.single i 2)
  let s2m : Finset (Fin n →₀ ℕ) :=
    (univ.powersetCard 2).image (fun t : Finset (Fin n) => ∑ i ∈ t, Finsupp.single i 1)
  s0 ∪ s1 ∪ s2p ∪ s2m

private lemma sum_deg_single {n : ℕ} (i : Fin n) (e : ℕ) :
    (Finsupp.single i e).sum (fun _ v => v) = e := by
  simp [Finsupp.sum_single_index]

private lemma mem_deg2Finset_iff {n : ℕ} (s : Fin n →₀ ℕ) :
    s ∈ deg2Finset n ↔ s.sum (fun _ e => e) ≤ 2 := by
  constructor
  · intro hs
    simp only [deg2Finset, mem_union, mem_singleton, mem_image, mem_univ, true_and,
      mem_powersetCard] at hs
    rcases hs with (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨t, ⟨_, htc⟩, rfl⟩)
    · simp
    · rw [sum_deg_single]; omega
    · rw [sum_deg_single]
    · have hsum : (∑ i ∈ t, Finsupp.single i (1 : ℕ)).sum (fun _ e => e) = t.card := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_comm]
      rw [hsum, htc]
  · intro hle
    simp only [deg2Finset, mem_union, mem_singleton, mem_image, mem_univ, true_and,
      mem_powersetCard]
    have hsupp_card : s.support.card ≤ s.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
        _ ≤ ∑ i ∈ s.support, s i := sum_le_sum fun i hi =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsc : s.support.card ≤ 2 := le_trans hsupp_card hle
    by_cases h0 : s.support.card = 0
    · left; left; left
      exact Finsupp.support_eq_empty.mp (card_eq_zero.mp h0)
    · by_cases h1 : s.support.card = 1
      · rcases card_eq_one.mp h1 with ⟨i, hi⟩
        have hsi : s i ≤ 2 := by
          have := hle
          rw [Finsupp.sum, hi, sum_singleton] at this
          exact this
        have hpos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hi]; simp))
        have hs_eq : s = Finsupp.single i (s i) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · have : j ∉ s.support := by rw [hi]; simp [hji]
            simp [Finsupp.notMem_support_iff.mp this, hji]
        have : s i = 1 ∨ s i = 2 := by omega
        rcases this with h | h
        · left; left; right; exact ⟨i, by rw [hs_eq, h]⟩
        · left; right; exact ⟨i, by rw [hs_eq, h]⟩
      · have h2 : s.support.card = 2 := by omega
        right
        refine ⟨s.support, ⟨subset_univ _, h2⟩, ?_⟩
        ext j
        have hall1 : ∀ i ∈ s.support, s i = 1 := by
          intro i hi
          by_contra hne
          have hge2 : 2 ≤ s i := by
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            omega
          have hsum_ge : 3 ≤ s.sum (fun _ e => e) := by
            rw [Finsupp.sum]
            have hrest : 1 ≤ ∑ k ∈ s.support.erase i, s k := by
              have hcard_e : (s.support.erase i).card = 1 := by
                rw [card_erase_of_mem hi, h2]
              rcases card_eq_one.mp hcard_e with ⟨k, hk⟩
              rw [hk, sum_singleton]
              exact Nat.pos_of_ne_zero
                (Finsupp.mem_support_iff.mp (mem_of_mem_erase (by rw [hk]; simp)))
            rw [← add_sum_erase _ _ hi]
            omega
          omega
        simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
        by_cases hj : j ∈ s.support
        · rw [sum_eq_single j (fun k _ hkj => if_neg hkj) (fun h => absurd hj h),
              if_pos rfl, hall1 j hj]
        · rw [sum_eq_zero fun k hk => if_neg (fun hkj : k = j => hj (hkj ▸ hk)),
              Finsupp.notMem_support_iff.mp hj]

private lemma card_deg2Finset (n : ℕ) : (deg2Finset n).card = (n + 2).choose 2 := by
  let s0 : Finset (Fin n →₀ ℕ) := {0}
  let s1 : Finset (Fin n →₀ ℕ) := univ.image (fun i : Fin n => Finsupp.single i 1)
  let s2p : Finset (Fin n →₀ ℕ) := univ.image (fun i : Fin n => Finsupp.single i 2)
  let s2m : Finset (Fin n →₀ ℕ) :=
    (univ.powersetCard 2).image (fun t : Finset (Fin n) => ∑ i ∈ t, Finsupp.single i 1)
  have hdeg0 : ∀ s ∈ s0, s.sum (fun _ e => e) = 0 := by simp [s0]
  have hdeg1 : ∀ s ∈ s1, s.sum (fun _ e => e) = 1 := by
    intro s hs; rcases mem_image.mp hs with ⟨i, _, rfl⟩; exact sum_deg_single i 1
  have hdeg2p : ∀ s ∈ s2p, s.sum (fun _ e => e) = 2 := by
    intro s hs; rcases mem_image.mp hs with ⟨i, _, rfl⟩; exact sum_deg_single i 2
  have hdeg2m : ∀ s ∈ s2m, s.sum (fun _ e => e) = 2 := by
    intro s hs; rcases mem_image.mp hs with ⟨t, ht, rfl⟩
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_comm,
          (mem_powersetCard.mp ht).2]
  have hd01 : Disjoint s0 s1 := disjoint_left.mpr fun s h0 h1 => by
    have := hdeg0 s h0; have := hdeg1 s h1; omega
  have hd02p : Disjoint (s0 ∪ s1) s2p := disjoint_left.mpr fun s h h2 => by
    have hb := hdeg2p s h2
    rcases mem_union.mp h with h0 | h1
    · have := hdeg0 s h0; omega
    · have := hdeg1 s h1; omega
  have hd2m : Disjoint (s0 ∪ s1 ∪ s2p) s2m := disjoint_left.mpr fun s h h2m => by
    rcases mem_image.mp h2m with ⟨t, ht, rfl⟩
    have htc := (mem_powersetCard.mp ht).2
    have hsupp_eq : (∑ i ∈ t, Finsupp.single i (1 : ℕ)).support = t := by
      ext j; simp only [Finsupp.mem_support_iff, Finsupp.finset_sum_apply, Finsupp.single_apply]
      by_cases hj : j ∈ t
      · rw [sum_eq_single j (fun k _ hkj => if_neg hkj) (fun h' => absurd hj h'), if_pos rfl]
        simp [hj]
      · rw [sum_eq_zero fun k hk => if_neg (fun hkj : k = j => hj (hkj ▸ hk))]; simp [hj]
    have hcard_s : (∑ i ∈ t, Finsupp.single i (1 : ℕ)).support.card = 2 := by rw [hsupp_eq, htc]
    rcases mem_union.mp h with h01 | h2p
    · rcases mem_union.mp h01 with h0 | h1
      · have := hdeg0 _ h0; have := hdeg2m _ h2m; omega
      · have := hdeg1 _ h1; have := hdeg2m _ h2m; omega
    · rcases mem_image.mp h2p with ⟨i, _, hi⟩
      have h1s : (Finsupp.single i (2 : ℕ)).support.card = 1 := by simp
      rw [hi] at h1s; omega
  have hc1 : s1.card = n := by
    rw [card_image_of_injective _ (fun i j h => by
      have := congr_arg (fun f : Fin n →₀ ℕ => f i) h
      by_contra hij; simp [hij] at this), card_fin]
  have hc2p : s2p.card = n := by
    rw [card_image_of_injective _ (fun i j h => by
      have := congr_arg (fun f : Fin n →₀ ℕ => f i) h
      by_contra hij; simp [hij] at this), card_fin]
  have hc2m : s2m.card = n.choose 2 := by
    rw [card_image_of_injOn (fun t1 _ t2 _ h => by
      ext j
      have h1 := congr_arg (fun f : Fin n →₀ ℕ => f j) h
      simp only [Finsupp.finset_sum_apply, Finsupp.single_apply] at h1
      by_cases hj1 : j ∈ t1 <;> by_cases hj2 : j ∈ t2
      · simp [hj1, hj2]
      · rw [sum_eq_single j (fun k _ hkj => if_neg hkj) (fun h' => absurd hj1 h'), if_pos rfl,
            sum_eq_zero fun k hk => if_neg (fun hkj : k = j => hj2 (hkj ▸ hk))] at h1
        omega
      · rw [sum_eq_zero fun k hk => if_neg (fun hkj : k = j => hj1 (hkj ▸ hk)),
            sum_eq_single j (fun k _ hkj => if_neg hkj) (fun h' => absurd hj2 h'), if_pos rfl] at h1
        omega
      · simp [hj1, hj2]), card_powersetCard, card_fin]
  change (s0 ∪ s1 ∪ s2p ∪ s2m).card = (n + 2).choose 2
  rw [card_union_of_disjoint hd2m, card_union_of_disjoint hd02p, card_union_of_disjoint hd01,
      card_singleton, hc1, hc2p, hc2m, Nat.choose_two_right (n + 2), Nat.choose_two_right n]
  have h1 : (n + 2) * (n + 2 - 1) = n * (n - 1) + 2 * (2 * n + 1) := by
    cases n with
    | zero => norm_num
    | succ n' => simp; ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  omega

private lemma finrank_degLE_two (n : ℕ) : Module.finrank ℂ (degLE n 2) = (n + 2).choose 2 := by
  let S := deg2Finset n
  let e : degLE n 2 ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun p s => p.val.coeff s.val
      invFun := fun f => ⟨∑ s : S, monomial s.val (f s), by
        change (∑ s : S, monomial s.val (f s)).totalDegree ≤ 2
        refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun s _ => ?_)
        refine le_trans (totalDegree_monomial_le _ _) ?_
        exact (mem_deg2Finset_iff s.val).mp s.property⟩
      left_inv := fun p => by
        apply Subtype.ext; ext d
        simp only [coeff_sum, coeff_monomial]
        by_cases hd : d ∈ S
        · rw [sum_eq_single ⟨d, hd⟩ (fun s _ hs => if_neg (fun h => hs (Subtype.ext h)))
              (fun h => absurd (mem_univ _) h), if_pos rfl]
        · rw [sum_eq_zero fun s _ => if_neg (fun h => hd (by exact h ▸ s.property))]
          symm; by_contra hne
          have hle : d.sum (fun _ e => e) ≤ 2 :=
            le_trans (le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e))
              (mem_support_iff.mpr hne)) p.property
          exact hd ((mem_deg2Finset_iff d).mpr hle)
      right_inv := fun f => by
        ext s; simp only [coeff_sum, coeff_monomial]
        rw [sum_eq_single s (fun t _ ht => if_neg (fun h => ht (Subtype.ext h)))
            (fun h => absurd (mem_univ _) h), if_pos rfl]
      map_add' := fun p q => by ext s; simp [coeff_add]
      map_smul' := fun c p => by ext s; simp [coeff_smul] }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_self, S, card_deg2Finset]

private noncomputable def degLE2Equiv (n : ℕ) : degLE n 2 ≃ₗ[ℂ] (deg2Finset n → ℂ) :=
  { toFun := fun p s => p.val.coeff s.val
    invFun := fun f => ⟨∑ s : deg2Finset n, monomial s.val (f s), by
      change (∑ s : deg2Finset n, monomial s.val (f s)).totalDegree ≤ 2
      refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun s _ => ?_)
      exact le_trans (totalDegree_monomial_le _ _) ((mem_deg2Finset_iff s.val).mp s.property)⟩
    left_inv := fun p => by
      apply Subtype.ext; ext d; simp only [coeff_sum, coeff_monomial]
      by_cases hd : d ∈ deg2Finset n
      · rw [sum_eq_single ⟨d, hd⟩ (fun s _ hs => if_neg (fun h => hs (Subtype.ext h)))
            (fun h => absurd (mem_univ _) h), if_pos rfl]
      · rw [sum_eq_zero fun s _ => if_neg (fun h => hd (by rw [← h]; exact s.property))]
        symm; by_contra hne
        exact hd ((mem_deg2Finset_iff d).mpr
          (le_trans (le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e))
            (mem_support_iff.mpr hne)) p.property))
    right_inv := fun f => by
      ext s; simp only [coeff_sum, coeff_monomial]
      rw [sum_eq_single s (fun t _ ht => if_neg (fun h => ht (Subtype.ext h)))
          (fun h => absurd (mem_univ _) h), if_pos rfl]
    map_add' := fun p q => by ext s; simp [coeff_add]
    map_smul' := fun c p => by ext s; simp [coeff_smul] }

private instance instFiniteDegLE2 (n : ℕ) : Module.Finite ℂ (degLE n 2) :=
  Module.Finite.equiv (degLE2Equiv n).symm

/-! ## Helper: Degree-preserving linear change of coords and `toLastPoly` -/

private lemma exists_eval_ne_zero {s : ℕ} (p : MvPolynomial (Fin s) ℂ) (hp : p ≠ 0) :
    ∃ v : Fin s → ℂ, eval v p ≠ 0 := by
  by_contra hall; push Not at hall
  exact hp (MvPolynomial.funext fun v => by simpa using hall v)

private lemma aeval_linear_totalDegree_le {s : ℕ} (L : Fin s → MvPolynomial (Fin s) ℂ)
    (hL : ∀ i, (L i).totalDegree ≤ 1) (p : MvPolynomial (Fin s) ℂ) :
    (aeval L p).totalDegree ≤ p.totalDegree := by
  rw [aeval_def, eval₂_eq']
  refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun d hd => ?_)
  refine le_trans (totalDegree_mul _ _) ?_
  rw [show (algebraMap ℂ (MvPolynomial (Fin s) ℂ) (coeff d p)) = C (coeff d p) from rfl,
      totalDegree_C, zero_add]
  refine le_trans (totalDegree_finset_prod _ _) ?_
  refine le_trans (sum_le_sum fun i _ => by
    calc ((L i) ^ d i).totalDegree ≤ d i * (L i).totalDegree := totalDegree_pow _ _
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hL i)
      _ = d i := mul_one _) ?_
  calc ∑ i : Fin s, d i = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ p.totalDegree := le_sup (f := fun s : Fin s →₀ ℕ => s.sum (fun _ e => e)) hd

private lemma exists_linEquiv_last {s : ℕ} (v : Fin (s + 1) → ℂ) (hv : v ≠ 0) :
    ∃ e : (Fin (s + 1) → ℂ) ≃ₗ[ℂ] (Fin (s + 1) → ℂ),
      e (Pi.single (Fin.last s) 1) = v := by
  let S : Submodule ℂ (Fin (s + 1) → ℂ) := Submodule.span ℂ {v}
  rcases Submodule.exists_isCompl S with ⟨T, hcompl⟩
  have hSdim : Module.finrank ℂ S = 1 := finrank_span_singleton hv
  have hTdim : Module.finrank ℂ T = s := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot,
        Module.finrank_fin_fun, hSdim] at hsum
    omega
  let bT := Module.finBasisOfFinrankEq ℂ T hTdim
  let f : (Fin (s + 1) → ℂ) →ₗ[ℂ] (Fin (s + 1) → ℂ) :=
    { toFun := fun t => (∑ i : Fin s, t (Fin.castSucc i) • (bT i).val) + t (Fin.last s) • v
      map_add' := fun t1 t2 => by
        simp only [Pi.add_apply, add_smul, sum_add_distrib]; abel
      map_smul' := fun c t => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sum, RingHom.id_apply] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hmemS : -(t (Fin.last s) • v) ∈ S :=
      Submodule.neg_mem S (Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_singleton v)))
    have hmemT : ∑ i : Fin s, t (Fin.castSucc i) • (bT i).val ∈ T :=
      Submodule.sum_mem T fun i _ => Submodule.smul_mem T _ (bT i).property
    have heq : ∑ i : Fin s, t (Fin.castSucc i) • (bT i).val = -(t (Fin.last s) • v) := by
      dsimp [f] at ht; exact eq_neg_of_add_eq_zero_left ht
    have hbot : ∑ i : Fin s, t (Fin.castSucc i) • (bT i).val = 0 := by
      have : ∑ i : Fin s, t (Fin.castSucc i) • (bT i).val ∈ S ⊓ T :=
        ⟨heq ▸ hmemS, hmemT⟩
      rw [hcompl.inf_eq_bot] at this; exact this
    have hv0 : t (Fin.last s) = 0 := by
      rw [hbot] at heq
      have := neg_eq_zero.mp heq.symm
      exact (smul_eq_zero.mp this).resolve_right hv
    have hsub : ∑ i : Fin s, t (Fin.castSucc i) • bT i = 0 := by
      apply Subtype.ext; simpa using hbot
    have hci := Fintype.linearIndependent_iff.mp bT.linearIndependent _ hsub
    ext j
    refine Fin.lastCases hv0 (fun i => hci i) j
  let e : (Fin (s + 1) → ℂ) ≃ₗ[ℂ] (Fin (s + 1) → ℂ) :=
    LinearEquiv.ofBijective f ⟨hfinj, LinearMap.injective_iff_surjective.mp hfinj⟩
  refine ⟨e, ?_⟩
  change f (Pi.single (Fin.last s) 1) = v
  simp [f, Ne.symm (Fin.castSucc_ne_last _)]

private noncomputable def linAlgHom {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j : Fin n, C (e (Pi.single j 1) i) * X j

private lemma eval_linAlgHom {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (p : MvPolynomial (Fin n) ℂ) (t : Fin n → ℂ) :
    eval t (linAlgHom e p) = eval (e t) p := by
  dsimp [linAlgHom]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval_X, hp, aeval_X, map_sum, eval_C]
    congr 1
    have ht : t = ∑ j : Fin n, t j • Pi.single j 1 := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [ht, map_sum]
    simp [map_smul, mul_comm]

private lemma totalDegree_linAlgHom_le {n : ℕ} (e : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (p : MvPolynomial (Fin n) ℂ) : (linAlgHom e p).totalDegree ≤ p.totalDegree := by
  refine aeval_linear_totalDegree_le _ (fun i => ?_) p
  refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun j _ => ?_)
  exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])

private lemma linAlgHom_comp_symm {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (p : MvPolynomial (Fin n) ℂ) :
    linAlgHom e.symm.toLinearMap (linAlgHom e.toLinearMap p) = p := by
  apply MvPolynomial.funext; intro t
  rw [eval_linAlgHom, eval_linAlgHom]
  simp

private lemma totalDegree_linAlgHom_eq {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (p : MvPolynomial (Fin n) ℂ) : (linAlgHom e.toLinearMap p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_linAlgHom_le _ _)
  calc p.totalDegree = (linAlgHom e.symm.toLinearMap (linAlgHom e.toLinearMap p)).totalDegree := by
        rw [linAlgHom_comp_symm]
    _ ≤ (linAlgHom e.toLinearMap p).totalDegree := totalDegree_linAlgHom_le _ _

private lemma eval_homogeneousComponent_smul {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (v : Fin n → ℂ) (k : ℕ) (t : ℂ) :
    eval (t • v) (homogeneousComponent k p) = t ^ k * eval v (homogeneousComponent k p) := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : d.sum (fun _ e => e) = k := by
    have := mem_support_iff.mp hd
    rw [coeff_homogeneousComponent] at this
    split_ifs at this with h <;> [exact h; exact absurd rfl this]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  have hprod : ∏ i ∈ d.support, t ^ d i = t ^ k := by
    rw [Finset.prod_pow_eq_pow_sum]; congr 1
  rw [hprod]; ring

private noncomputable def toLastPoly {s : ℕ} :
    MvPolynomial (Fin (s + 1)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin s) ℂ) :=
  aeval (Fin.lastCases Polynomial.X (fun i => Polynomial.C (X i)))

private lemma eval_toLastPoly {s : ℕ} (p : MvPolynomial (Fin (s + 1)) ℂ)
    (y : Fin s → ℂ) (t : ℂ) :
    Polynomial.eval t ((toLastPoly p).map (eval y)) = eval (Fin.snoc y t) p := by
  dsimp [toLastPoly]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    refine Fin.lastCases ?_ ?_ i
    · simp [map_mul, hp]
    · intro j; simp [map_mul, hp]

private lemma toLastPoly_coeff_eq_zero_of_gt {s : ℕ} (p : MvPolynomial (Fin (s + 1)) ℂ)
    {j : ℕ} (hj : p.totalDegree < j) : (toLastPoly p).coeff j = 0 := by
  dsimp [toLastPoly]; rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun d hd => ?_
  have hprod : (∏ i : Fin (s + 1),
      (Fin.lastCases Polynomial.X (fun k => Polynomial.C (X k)) i :
        Polynomial (MvPolynomial (Fin s) ℂ)) ^ d i) =
      Polynomial.C (∏ k : Fin s, (X k : MvPolynomial (Fin s) ℂ) ^ d (Fin.castSucc k)) *
        Polynomial.X ^ d (Fin.last s) := by
    rw [Fin.prod_univ_castSucc]; simp [map_prod, map_pow]
  have hC : algebraMap ℂ (Polynomial (MvPolynomial (Fin s) ℂ)) (coeff d p) =
      Polynomial.C (C (coeff d p)) := rfl
  rw [hprod, hC, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  have hd_sum : d (Fin.last s) ≤ p.totalDegree := by
    have hle := le_sup (f := fun e : Fin (s + 1) →₀ ℕ => e.sum (fun _ v => v)) hd
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc] at hle
    exact le_trans (Nat.le_add_left _ _) hle
  rw [if_neg (by omega)]

private lemma toLastPoly_coeff_deg_le' {s : ℕ} (p : MvPolynomial (Fin (s + 1)) ℂ)
    {D : ℕ} (hp : p.totalDegree ≤ D) {j : ℕ} (hj : j ≤ D) :
    ((toLastPoly p).coeff j).totalDegree + j ≤ D := by
  have hsum_le : ((toLastPoly p).coeff j).totalDegree ≤ D - j := by
    dsimp [toLastPoly]; rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
    refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun d hd => ?_)
    have hprod : (∏ i : Fin (s + 1),
        (Fin.lastCases Polynomial.X (fun k => Polynomial.C (X k)) i :
          Polynomial (MvPolynomial (Fin s) ℂ)) ^ d i) =
        Polynomial.C (∏ k : Fin s, (X k : MvPolynomial (Fin s) ℂ) ^ d (Fin.castSucc k)) *
          Polynomial.X ^ d (Fin.last s) := by
      rw [Fin.prod_univ_castSucc]; simp [map_prod, map_pow]
    have hC : algebraMap ℂ (Polynomial (MvPolynomial (Fin s) ℂ)) (coeff d p) =
        Polynomial.C (C (coeff d p)) := rfl
    rw [hprod, hC, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjd
    · subst hjd
      refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, zero_add]
      refine le_trans (totalDegree_finset_prod _ _) ?_
      have hsum : ∑ k : Fin s, ((X k : MvPolynomial (Fin s) ℂ) ^ d (Fin.castSucc k)).totalDegree ≤
          ∑ k : Fin s, d (Fin.castSucc k) :=
        sum_le_sum fun k _ => le_trans (totalDegree_pow _ _) (by simp [totalDegree_X])
      have htot : (∑ k : Fin s, d (Fin.castSucc k)) + d (Fin.last s) ≤ D := by
        have hle := le_trans (le_sup (f := fun e : Fin (s + 1) →₀ ℕ => e.sum (fun _ v => v)) hd) hp
        rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc] at hle
      omega
    · simp
  omega

private lemma toLastPoly_top_coeff {s : ℕ} (p : MvPolynomial (Fin (s + 1)) ℂ) :
    (toLastPoly p).coeff p.totalDegree = C (p.coeff (Finsupp.single (Fin.last s) p.totalDegree)) := by
  dsimp [toLastPoly]; rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  have hterm : ∀ d ∈ p.support,
      ((algebraMap ℂ (Polynomial (MvPolynomial (Fin s) ℂ)) (coeff d p)) *
        ∏ i : Fin (s + 1), (Fin.lastCases Polynomial.X (fun k => Polynomial.C (X k)) i :
          Polynomial (MvPolynomial (Fin s) ℂ)) ^ d i).coeff p.totalDegree =
        if d = Finsupp.single (Fin.last s) p.totalDegree then C (coeff d p) else 0 := by
    intro d hd
    have hprod : (∏ i : Fin (s + 1),
        (Fin.lastCases Polynomial.X (fun k => Polynomial.C (X k)) i :
          Polynomial (MvPolynomial (Fin s) ℂ)) ^ d i) =
        Polynomial.C (∏ k : Fin s, (X k : MvPolynomial (Fin s) ℂ) ^ d (Fin.castSucc k)) *
          Polynomial.X ^ d (Fin.last s) := by
      rw [Fin.prod_univ_castSucc]; simp [map_prod, map_pow]
    have hC : algebraMap ℂ (Polynomial (MvPolynomial (Fin s) ℂ)) (coeff d p) =
        Polynomial.C (C (coeff d p)) := rfl
    rw [hprod, hC, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    have htot : (∑ k : Fin s, d (Fin.castSucc k)) + d (Fin.last s) ≤ p.totalDegree := by
      have hle := le_sup (f := fun e : Fin (s + 1) →₀ ℕ => e.sum (fun _ v => v)) hd
      rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_castSucc] at hle
    by_cases heq : d = Finsupp.single (Fin.last s) p.totalDegree
    · subst heq; simp [Ne.symm (Fin.castSucc_ne_last _)]
    · rw [if_neg heq]
      split_ifs with hjd
      · exfalso; apply heq
        have hsum0 : ∑ k : Fin s, d (Fin.castSucc k) = 0 := by omega
        ext i; refine Fin.lastCases (by simp [hjd]) (fun k => ?_) i
        have hk0 : d (Fin.castSucc k) = 0 :=
          (sum_eq_zero_iff.mp hsum0) k (mem_univ k)
        simp [hk0, Ne.symm (Fin.castSucc_ne_last _)]
      · rfl
  rw [sum_congr rfl hterm]
  by_cases hmem : Finsupp.single (Fin.last s) p.totalDegree ∈ p.support
  · rw [sum_eq_single _ (fun d _ hd => if_neg hd) (fun h => absurd hmem h), if_pos rfl]
  · rw [sum_eq_zero fun d hd => if_neg (fun h : d = Finsupp.single (Fin.last s) p.totalDegree => hmem (h ▸ hd)),
        notMem_support_iff.mp hmem, map_zero]

private lemma coeff_top_linAlgHom_last {s : ℕ} (e : (Fin (s + 1) → ℂ) ≃ₗ[ℂ] (Fin (s + 1) → ℂ))
    (v : Fin (s + 1) → ℂ) (hv : e (Pi.single (Fin.last s) 1) = v)
    (p : MvPolynomial (Fin (s + 1)) ℂ) :
    (linAlgHom e.toLinearMap p).coeff (Finsupp.single (Fin.last s) p.totalDegree) =
      eval v (homogeneousComponent p.totalDegree p) := by
  let q : Polynomial ℂ := (toLastPoly (linAlgHom e.toLinearMap p)).map (eval 0)
  have hdeg_eq : (linAlgHom e.toLinearMap p).totalDegree = p.totalDegree :=
    totalDegree_linAlgHom_eq e p
  have hq_coeff : q.coeff p.totalDegree =
      (linAlgHom e.toLinearMap p).coeff (Finsupp.single (Fin.last s) p.totalDegree) := by
    dsimp [q]; rw [Polynomial.coeff_map, ← hdeg_eq, toLastPoly_top_coeff, eval_C]
  have hq_eq : q = ∑ d ∈ p.support,
      Polynomial.C (coeff d p * ∏ i ∈ d.support, v i ^ d i) *
        Polynomial.X ^ (d.sum (fun _ e => e)) := by
    apply Polynomial.funext; intro t
    rw [Polynomial.eval_finset_sum]
    have hlhs : Polynomial.eval t q = eval (t • v) p := by
      dsimp [q]; rw [eval_toLastPoly, eval_linAlgHom]
      have hsnoc : Fin.snoc (0 : Fin s → ℂ) t = t • Pi.single (Fin.last s) 1 := by
        ext i; refine Fin.lastCases (by simp) (fun k => by simp [Ne.symm (Fin.castSucc_ne_last _)]) i
      rw [hsnoc, map_smul, show e.toLinearMap _ = v from hv]
    rw [hlhs, eval_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    have hprod : ∏ i ∈ d.support, t ^ d i = t ^ d.sum (fun _ e => e) := by
      rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
    rw [hprod]; ring
  rw [← hq_coeff, hq_eq, Polynomial.finsetSum_coeff]
  have hrhs : eval v (homogeneousComponent p.totalDegree p) =
      ∑ d ∈ p.support, if d.sum (fun _ e => e) = p.totalDegree
        then coeff d p * ∏ i ∈ d.support, v i ^ d i else 0 := by
    rw [eval_eq]
    have hsub : (homogeneousComponent p.totalDegree p).support ⊆ p.support := by
      intro d hd; rw [mem_support_iff, coeff_homogeneousComponent] at hd
      split_ifs at hd with h <;> [exact mem_support_iff.mpr hd; exact absurd rfl hd]
    rw [Finset.sum_subset hsub (fun d _ hd => by
      rw [notMem_support_iff.mp hd, zero_mul])]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_homogeneousComponent]
    by_cases h : p.totalDegree = d.sum (fun _ e => e)
    · have h' : Finsupp.degree d = p.totalDegree := h.symm
      rw [if_pos h', if_pos h.symm]
    · have h' : Finsupp.degree d ≠ p.totalDegree := Ne.symm h
      rw [if_neg h', if_neg (Ne.symm h), zero_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : p.totalDegree = d.sum (fun _ e => e)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-! ## Helper: Generic direction avoiding finitely many nonzero polys -/

private lemma exists_good_direction' {s : ℕ} (hs : 1 ≤ s)
    {g0 : MvPolynomial (Fin (s + 1)) ℂ} (hg0 : g0 ≠ 0) (hk_pos : 1 ≤ g0.totalDegree)
    {Z : Set (Fin (s + 1) → ℂ)} (hZ_fin : Z.Finite) :
    ∃ v : Fin (s + 1) → ℂ, v ≠ 0 ∧
      eval v (homogeneousComponent g0.totalDegree g0) ≠ 0 ∧
      ∀ z1 ∈ Z, ∀ z2 ∈ Z, z1 ≠ z2 → ¬ ∃ c : ℂ, z1 - z2 = c • v := by
  let k := g0.totalDegree
  let hk : MvPolynomial (Fin (s + 1)) ℂ := homogeneousComponent k g0
  have hhk_ne : hk ≠ 0 := by
    intro h0
    rcases exists_mem_eq_sup g0.support (support_nonempty.mpr hg0) (fun d => d.sum fun _ e => e) with ⟨d, hd, hdk⟩
    have hc := congr_arg (coeff d) h0
    rw [coeff_homogeneousComponent, show Finsupp.degree d = k from hdk.symm, if_pos rfl, coeff_zero] at hc
    exact (mem_support_iff.mp hd) hc
  let pairs : Finset ((Fin (s + 1) → ℂ) × (Fin (s + 1) → ℂ)) :=
    (hZ_fin.toFinset ×ˢ hZ_fin.toFinset).filter fun p => p.1 ≠ p.2
  let badPoly : (Fin (s + 1) → ℂ) × (Fin (s + 1) → ℂ) → MvPolynomial (Fin (s + 1)) ℂ := fun p =>
    let d := p.1 - p.2
    if h1 : ∃ i, d i ≠ 0 then
      if h2 : ∃ j, j ≠ h1.choose then
        C (d h2.choose) * X h1.choose - C (d h1.choose) * X h2.choose
      else 1
    else 1
  have hbad_ne : ∀ p ∈ pairs, badPoly p ≠ 0 := by
    intro p _
    dsimp [badPoly]
    split_ifs with h1 h2
    · set a := h1.choose; set b := h2.choose
      have hba : b ≠ a := h2.choose_spec
      have hda : (p.1 - p.2) a ≠ 0 := h1.choose_spec
      intro h0
      have hc := congr_arg (coeff (Finsupp.single b 1)) h0
      have hne_sb : Finsupp.single a (1 : ℕ) ≠ Finsupp.single b 1 := fun h => by
        have := congr_arg (fun f : Fin (s + 1) →₀ ℕ => f a) h; simp [hba.symm] at this
      simp only [coeff_sub, coeff_C_mul, coeff_X'] at hc
      rw [if_neg hne_sb, if_pos (by simp), mul_zero, mul_one, zero_sub, coeff_zero, neg_eq_zero] at hc
      exact hda hc
    · exact one_ne_zero
    · exact one_ne_zero
  let P : MvPolynomial (Fin (s + 1)) ℂ := hk * ∏ p ∈ pairs, badPoly p
  have hP_ne : P ≠ 0 := mul_ne_zero hhk_ne (prod_ne_zero_iff.mpr hbad_ne)
  rcases exists_eval_ne_zero P hP_ne with ⟨v, hv⟩
  rw [map_mul, mul_ne_zero_iff] at hv
  have hv_ne : v ≠ 0 := fun hv0 => by
    have h0 : eval 0 hk = 0 := by
      rw [eval_eq]
      refine sum_eq_zero fun d hd => ?_
      have hdk : d.sum (fun _ e => e) = k := by
        have := mem_support_iff.mp hd
        rw [coeff_homogeneousComponent] at this
        split_ifs at this with h <;> [exact h; exact absurd rfl this]
      have hex : ∃ i ∈ d.support, d i ≠ 0 := by
        by_contra hall; push Not at hall
        have : d.sum (fun _ e => e) = 0 := sum_eq_zero hall
        omega
      rcases hex with ⟨i, hi, hdi⟩
      have hprod0 : ∏ j ∈ d.support, ((0 : Fin (s + 1) → ℂ) j) ^ d j = 0 :=
        prod_eq_zero hi (by simp [zero_pow hdi])
      rw [hprod0, mul_zero]
    exact hv.1 (hv0 ▸ h0)
  refine ⟨v, hv_ne, hv.1, ?_⟩
  intro z1 hz1 z2 hz2 hne ⟨c, hc⟩
  have hmem : (z1, z2) ∈ pairs := by
    simp [pairs, hZ_fin.mem_toFinset, hz1, hz2, hne]
  have hbnz : eval v (badPoly (z1, z2)) ≠ 0 := by
    have hp := hv.2; rw [map_prod, prod_ne_zero_iff] at hp; exact hp (z1, z2) hmem
  have hex_i : ∃ i, (z1 - z2) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (sub_eq_zero.mp (funext hall))
  have h2 : ∃ j : Fin (s + 1), j ≠ hex_i.choose := by
    by_cases h0 : (⟨0, by omega⟩ : Fin (s + 1)) = hex_i.choose
    · exact ⟨⟨1, by omega⟩, fun h1 => by have := h1.trans h0.symm; simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hbp : badPoly (z1, z2) =
      C ((z1 - z2) h2.choose) * X hex_i.choose - C ((z1 - z2) hex_i.choose) * X h2.choose := by
    dsimp only [badPoly]
    rw [dif_pos hex_i, dif_pos h2]
  rw [hbp] at hbnz
  simp only [map_sub, map_mul, eval_C, eval_X] at hbnz
  have hca := congr_fun hc hex_i.choose
  have hcb := congr_fun hc h2.choose
  simp only [Pi.smul_apply, smul_eq_mul] at hca hcb
  rw [hca, hcb] at hbnz
  exact hbnz (by ring)

/-! ## Helper: Newton-basis companion matrix resultant (Part 5) -/

/-- Companion matrix of monic `t^k + ∑_{i<k} b_i t^i` over a commutative ring `R`. -/
private def compMat {R : Type*} [CommRing R] (k : ℕ) (b : Fin k → R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j =>
    (if j.val + 1 = i.val then (1 : R) else 0) +
    (if j.val + 1 = k then -(b i) else 0)

/-- Lower-bidiagonal matrix with diagonal `roots r` and subdiagonal `1`. -/
private def lowerBidiag {R : Type*} [CommRing R] (k : ℕ) (roots : Fin k → R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j =>
    (if i = j then roots i else 0) +
    (if j.val + 1 = i.val then (1 : R) else 0)

/-- Partial Newton polynomial `p_j(t) = ∏_{r < j} (t - roots r)`. -/
private noncomputable def newtonPoly (k : ℕ) (roots : Fin k → ℂ) (j : ℕ) : Polynomial ℂ :=
  ∏ r ∈ (univ : Finset (Fin k)).filter (fun r => r.val < j),
    (Polynomial.X - Polynomial.C (roots r))

private lemma newtonPoly_succ {k : ℕ} (roots : Fin k → ℂ) {j : ℕ} (hj : j < k) :
    newtonPoly k roots (j + 1) =
      newtonPoly k roots j * (Polynomial.X - Polynomial.C (roots ⟨j, hj⟩)) := by
  unfold newtonPoly
  have hfilt : (univ : Finset (Fin k)).filter (fun r => r.val < j + 1) =
      insert ⟨j, hj⟩ ((univ : Finset (Fin k)).filter (fun r => r.val < j)) := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hfilt, prod_insert (by simp)]
  ring

private lemma newtonPoly_monic {k : ℕ} (roots : Fin k → ℂ) {j : ℕ} (hj : j ≤ k) :
    (newtonPoly k roots j).Monic := by
  induction j with
  | zero => simp [newtonPoly]
  | succ j ih =>
    rw [newtonPoly_succ roots (by omega)]
    exact (ih (by omega)).mul (Polynomial.monic_X_sub_C _)

private lemma newtonPoly_natDegree {k : ℕ} (roots : Fin k → ℂ) {j : ℕ} (hj : j ≤ k) :
    (newtonPoly k roots j).natDegree = j := by
  induction j with
  | zero => simp [newtonPoly]
  | succ j ih =>
    rw [newtonPoly_succ roots (by omega),
        (ih (by omega) |> fun _ => Polynomial.natDegree_mul
          (newtonPoly_monic roots (by omega)).ne_zero
          (Polynomial.monic_X_sub_C _).ne_zero),
        ih (by omega), Polynomial.natDegree_X_sub_C]

private lemma compMat_mul_newton {k : ℕ} (b : Fin k → ℂ) (roots : Fin k → ℂ)
    (hfac : Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (b i) * Polynomial.X ^ i.val =
      newtonPoly k roots k) :
    let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (newtonPoly k roots j.val).coeff i.val
    compMat k b * U = U * lowerBidiag k roots := by
  intro U
  ext i j
  -- Expand LHS: (compMat * U) i j = (if i > 0 then coeff (i-1) p_j else 0) - b_i * coeff (k-1) p_j
  have hlhs : (compMat k b * U) i j =
      (if h : 0 < i.val then (newtonPoly k roots j.val).coeff (i.val - 1) else 0) -
        b i * (newtonPoly k roots j.val).coeff (k - 1) := by
    simp only [Matrix.mul_apply, compMat, U, Matrix.of_apply, add_mul, sum_add_distrib]
    have hs1 : ∑ l : Fin k, (if l.val + 1 = i.val then (1 : ℂ) else 0) *
        (newtonPoly k roots j.val).coeff l.val =
        if h : 0 < i.val then (newtonPoly k roots j.val).coeff (i.val - 1) else 0 := by
      split_ifs with hi
      · rw [sum_eq_single ⟨i.val - 1, by omega⟩ (fun l _ hl => by
            have : l.val + 1 ≠ i.val := fun he => hl (Fin.ext (by change l.val = i.val - 1; omega))
            simp [this]) (fun h => absurd (mem_univ _) h)]
        simp [show i.val - 1 + 1 = i.val by omega]
      · refine sum_eq_zero fun l _ => ?_
        have : l.val + 1 ≠ i.val := by omega
        simp [this]
    have hs2 : ∑ l : Fin k, (if l.val + 1 = k then -(b i) else 0) *
        (newtonPoly k roots j.val).coeff l.val =
        -(b i * (newtonPoly k roots j.val).coeff (k - 1)) := by
      have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      rw [sum_eq_single ⟨k - 1, by omega⟩ (fun l _ hl => by
          have : l.val + 1 ≠ k := fun he => hl (Fin.ext (by change l.val = k - 1; omega))
          simp [this]) (fun h => absurd (mem_univ _) h)]
      simp [show k - 1 + 1 = k by omega]
    rw [hs1, hs2, sub_eq_add_neg]
  -- Expand RHS: (U * L) i j = coeff i p_j * roots j + (if j+1 < k then coeff i p_{j+1} else 0)
  have hrhs : (U * lowerBidiag k roots) i j =
      (newtonPoly k roots j.val).coeff i.val * roots j +
        if h : j.val + 1 < k then (newtonPoly k roots (j.val + 1)).coeff i.val else 0 := by
    simp only [Matrix.mul_apply, U, lowerBidiag, Matrix.of_apply, mul_add, sum_add_distrib]
    have hs1 : ∑ l : Fin k, (newtonPoly k roots l.val).coeff i.val *
        (if l = j then roots l else 0) = (newtonPoly k roots j.val).coeff i.val * roots j := by
      rw [sum_eq_single j (fun l _ hl => by simp [hl]) (fun h => absurd (mem_univ _) h)]; simp
    have hs2 : ∑ l : Fin k, (newtonPoly k roots l.val).coeff i.val *
        (if j.val + 1 = l.val then (1 : ℂ) else 0) =
        if h : j.val + 1 < k then (newtonPoly k roots (j.val + 1)).coeff i.val else 0 := by
      split_ifs with hj
      · rw [sum_eq_single ⟨j.val + 1, hj⟩ (fun l _ hl => by
            have : j.val + 1 ≠ l.val := fun he => hl (Fin.ext he.symm)
            simp [this]) (fun h => absurd (mem_univ _) h)]
        simp
      · refine sum_eq_zero fun l _ => ?_
        have : j.val + 1 ≠ l.val := by omega
        simp [this]
    rw [hs1, hs2]
  rw [hlhs, hrhs]
  have hXmul : (Polynomial.X * newtonPoly k roots j.val).coeff i.val =
      if h : 0 < i.val then (newtonPoly k roots j.val).coeff (i.val - 1) else 0 := by
    cases hi : i.val with
    | zero => simp [Polynomial.coeff_X_mul_zero]
    | succ i' => simp [Polynomial.coeff_X_mul]
  rw [← hXmul]
  have hstep : Polynomial.X * newtonPoly k roots j.val =
      newtonPoly k roots (j.val + 1) + Polynomial.C (roots j) * newtonPoly k roots j.val := by
    rw [newtonPoly_succ roots j.isLt]; ring
  rw [hstep, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_comm (roots j)]
  by_cases hj : j.val + 1 < k
  · rw [dif_pos hj]
    have htop0 : (newtonPoly k roots j.val).coeff (k - 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [newtonPoly_natDegree roots (le_of_lt j.isLt)]; omega)
    rw [htop0, mul_zero, sub_zero, add_comm]
  · have hjk : j.val + 1 = k := by omega
    have htop1 : (newtonPoly k roots j.val).coeff (k - 1) = 1 := by
      have hdeg := newtonPoly_natDegree roots (le_of_lt j.isLt)
      have hmon := newtonPoly_monic roots (le_of_lt j.isLt)
      have hl : (newtonPoly k roots j.val).coeff (newtonPoly k roots j.val).natDegree = 1 := hmon.leadingCoeff
      rw [hdeg] at hl
      rw [show k - 1 = j.val by omega]
      exact hl
    rw [dif_neg hj, htop1, mul_one, hjk, ← hfac,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
        Polynomial.finsetSum_coeff]
    have hbi : (∑ l : Fin k, (Polynomial.C (b l) * Polynomial.X ^ l.val).coeff i.val) = b i := by
      rw [sum_eq_single i (fun l _ hl => by
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun he => hl (Fin.ext he.symm))])
          (fun h => absurd (mem_univ _) h),
          Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    rw [hbi]; ring

private lemma det_newton_eq_one {k : ℕ} (roots : Fin k → ℂ) :
    (Matrix.of fun i j : Fin k => (newtonPoly k roots j.val).coeff i.val).det = 1 := by
  have hut : Matrix.BlockTriangular (Matrix.of fun i j : Fin k => (newtonPoly k roots j.val).coeff i.val) id := by
    intro i j hij
    change (newtonPoly k roots j.val).coeff i.val = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [newtonPoly_natDegree roots (le_of_lt j.isLt)]; exact hij)
  rw [Matrix.det_of_upperTriangular hut]
  refine prod_eq_one fun i _ => ?_
  change (newtonPoly k roots i.val).coeff i.val = 1
  have hdeg := newtonPoly_natDegree roots (le_of_lt i.isLt)
  have hmon := newtonPoly_monic roots (le_of_lt i.isLt)
  have hl : (newtonPoly k roots i.val).coeff (newtonPoly k roots i.val).natDegree = 1 := hmon.leadingCoeff
  rw [hdeg] at hl
  exact hl

private lemma det_sum_smul_lowerBidiag_pow {R : Type*} [CommRing R] {k D : ℕ}
    (roots : Fin k → ℂ) (c : ℂ →+* R) (a : Fin (D + 1) → R) :
    (∑ d : Fin (D + 1), a d • ((lowerBidiag k roots).map c) ^ d.val).det =
      ∏ r : Fin k, ∑ d : Fin (D + 1), a d * c (roots r) ^ d.val := by
  let L : Matrix (Fin k) (Fin k) R := (lowerBidiag k roots).map c
  have hL_lt : ∀ i j : Fin k, i < j → L i j = 0 := by
    intro i j hij; simp [L, lowerBidiag, show i ≠ j by omega, show ¬(j.val + 1 = i.val) by omega]
  have hL_diag : ∀ i : Fin k, L i i = c (roots i) := by
    intro i; simp [L, lowerBidiag, show ¬(i.val + 1 = i.val) by omega]
  have hpow_lt : ∀ d : ℕ, (∀ i j : Fin k, i < j → (L ^ d) i j = 0) ∧
      (∀ i : Fin k, (L ^ d) i i = c (roots i) ^ d) := by
    intro d; induction d with
    | zero => exact ⟨fun i j hij => by simp [show i ≠ j by omega], fun i => by simp⟩
    | succ d ih =>
      constructor
      · intro i j hij; rw [pow_succ, Matrix.mul_apply]
        refine sum_eq_zero fun l _ => ?_
        by_cases h1 : i < l
        · rw [ih.1 i l h1, zero_mul]
        · rw [hL_lt l j (by omega), mul_zero]
      · intro i; rw [pow_succ, Matrix.mul_apply, sum_eq_single i]
        · rw [ih.2 i, hL_diag i, pow_succ]
        · intro l _ hli
          by_cases h1 : i < l
          · rw [ih.1 i l h1, zero_mul]
          · rw [hL_lt l i (by omega), mul_zero]
        · intro h; exact absurd (mem_univ i) h
  let M : Matrix (Fin k) (Fin k) R := ∑ d : Fin (D + 1), a d • L ^ d.val
  have hM_tri : Matrix.BlockTriangular M OrderDual.toDual := by
    intro i j hij
    change M i j = 0
    dsimp [M]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_eq_zero fun d _ => by rw [(hpow_lt d.val).1 i j hij, mul_zero]
  rw [Matrix.det_of_lowerTriangular M hM_tri]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp [M]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun d _ => by rw [(hpow_lt d.val).2 i]

/-- Degree bound for entries of `compMat(b)^d`: `totalDegree + i ≤ d + j`. -/
private lemma compMat_pow_deg_le {s k : ℕ} (b : Fin k → MvPolynomial (Fin s) ℂ)
    (hb : ∀ i : Fin k, (b i).totalDegree + i.val ≤ k) :
    ∀ (d : ℕ) (i j : Fin k),
      (compMat k b ^ d) i j = 0 ∨ ((compMat k b ^ d) i j).totalDegree + i.val ≤ d + j.val := by
  intro d
  induction d with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij; right; simp [totalDegree_one]
    · left; simp [hij]
  | succ d ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    have hterm : ∀ l : Fin k,
        compMat k b i l * (compMat k b ^ d) l j = 0 ∨
        (compMat k b i l * (compMat k b ^ d) l j).totalDegree + i.val ≤ d + 1 + j.val := by
      intro l
      rcases ih l j with h0 | hle
      · left; simp [h0]
      · have hC : compMat k b i l = 0 ∨ (compMat k b i l).totalDegree + i.val ≤ 1 + l.val := by
          simp only [compMat, Matrix.of_apply]
          by_cases h1 : l.val + 1 = i.val
          · by_cases h2 : l.val + 1 = k
            · exfalso; have := i.isLt; omega
            · have hval : (if l.val + 1 = i.val then (1 : MvPolynomial (Fin s) ℂ) else 0) +
                  (if l.val + 1 = k then -b i else 0) = 1 := by rw [if_pos h1, if_neg h2, add_zero]
              right; rw [hval, totalDegree_one]; omega
          · by_cases h2 : l.val + 1 = k
            · have hki : k ≠ i.val := by have := i.isLt; omega
              have hval : (if l.val + 1 = i.val then (1 : MvPolynomial (Fin s) ℂ) else 0) +
                  (if l.val + 1 = k then -b i else 0) = -b i := by rw [if_neg h1, if_pos h2, zero_add]
              right; rw [hval, totalDegree_neg]; have := hb i; omega
            · left; rw [if_neg h1, if_neg h2, add_zero]
        rcases hC with hC0 | hCle
        · left; simp [hC0]
        · right
          have := totalDegree_mul (compMat k b i l) ((compMat k b ^ d) l j)
          omega
    by_cases hall0 : ∑ l : Fin k, compMat k b i l * (compMat k b ^ d) l j = 0
    · left; exact hall0
    · right
      have hmax : (∑ l : Fin k, compMat k b i l * (compMat k b ^ d) l j).totalDegree + i.val ≤
          d + 1 + j.val := by
        have hsup : (∑ l : Fin k, compMat k b i l * (compMat k b ^ d) l j).totalDegree ≤
            d + 1 + j.val - i.val := by
          refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun l _ => ?_)
          rcases hterm l with h0 | hle
          · simp [h0]
          · omega
        have hi_le : i.val ≤ d + 1 + j.val := by
          by_contra hgt
          have : ∑ l : Fin k, compMat k b i l * (compMat k b ^ d) l j = 0 :=
            sum_eq_zero fun l _ => (hterm l).resolve_right (by omega)
          exact hall0 this
        omega
      exact hmax

/-- Common zero bound for a family of polynomials of degree `≤ D` in `ℂ^s` (Part 5). -/
private lemma card_common_zeros_le :
    ∀ (s D : ℕ) (m : ℕ) (G : Fin m → MvPolynomial (Fin s) ℂ),
      (∀ i, (G i).totalDegree ≤ D) →
      ∀ Z : Set (Fin s → ℂ), Z = {x | ∀ i, eval x (G i) = 0} → Z.Finite →
      Z.ncard ≤ if s = 0 then 1 else D ^ (2 ^ (s - 1))
  | 0, _, _, _, _, Z, _, _ => by
    simp only [↓reduceIte]
    calc Z.ncard ≤ (Set.univ : Set (Fin 0 → ℂ)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = 1 := by simp [Set.ncard_univ]
  | 1, D, m, G, hdeg, Z, hZ_eq, hZ_fin => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, pow_one]
    by_cases hZe : Z = ∅
    · rw [hZe]; simp
    have hex : ∃ i, G i ≠ 0 := by
      by_contra hall; push Not at hall
      have hU : Z = Set.univ := by rw [hZ_eq]; ext x; simp [hall]
      rw [hU] at hZ_fin
      have : (Set.univ : Set (Fin 1 → ℂ)).Infinite :=
        Set.infinite_univ_iff.mpr (Infinite.of_injective (fun c : ℂ => fun _ => c)
          (fun a b h => congr_fun h 0))
      exact this hZ_fin
    rcases hex with ⟨i, hi⟩
    let q : Polynomial ℂ := aeval (fun _ : Fin 1 => Polynomial.X) (G i)
    have hq_ne : q ≠ 0 := by
      intro h0; apply hi; apply MvPolynomial.funext; intro x
      have := congr_arg (Polynomial.eval (x 0)) h0
      have hev : Polynomial.eval (x 0) q = eval x (G i) := by
        dsimp [q]
        induction (G i) using MvPolynomial.induction_on with
        | C c => simp
        | add p1 p2 h1 h2 => simp [map_add, h1, h2]
        | mul_X p1 j h1 => fin_cases j; simp [map_mul, h1]
      rwa [hev, Polynomial.eval_zero] at this
    have hq_deg : q.natDegree ≤ D := by
      have h1 : q.natDegree ≤ (G i).totalDegree := by
        dsimp [q]; rw [aeval_def, eval₂_eq']
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun d hd => ?_)
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        have hprod : ∏ _j : Fin 1, (Polynomial.X : Polynomial ℂ) ^ d _j = Polynomial.X ^ d 0 := by simp
        rw [hprod, Polynomial.natDegree_X_pow]
        calc d 0 = ∑ j : Fin 1, d j := by simp
          _ = d.sum (fun _ v => v) := (Finsupp.sum_fintype d (fun _ v => v) (fun _ => rfl)).symm
          _ ≤ (G i).totalDegree := le_sup (f := fun e : Fin 1 →₀ ℕ => e.sum (fun _ v => v)) hd
      exact le_trans h1 (hdeg i)
    have hsub : Z ⊆ (fun c : ℂ => fun _ : Fin 1 => c) '' (q.roots.toFinset : Set ℂ) := by
      intro x hx
      refine ⟨x 0, ?_, by ext j; fin_cases j; rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      have hev : Polynomial.eval (x 0) q = eval x (G i) := by
        dsimp [q]
        induction (G i) using MvPolynomial.induction_on with
        | C c => simp
        | add p1 p2 h1 h2 => simp [map_add, h1, h2]
        | mul_X p1 j h1 => fin_cases j; simp [map_mul, h1]
      rw [hev]
      have hx' : ∀ j, eval x (G j) = 0 := by rw [hZ_eq] at hx; exact hx
      exact hx' i
    calc Z.ncard ≤ ((fun c : ℂ => fun _ : Fin 1 => c) '' (q.roots.toFinset : Set ℂ)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (q.roots.toFinset : Set ℂ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = q.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ D := hq_deg
  | s + 2, D, m, G, hdeg, Z, hZ_eq, hZ_fin => by
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show s + 2 - 1 = s + 1 by omega]
    by_cases hZe : Z = ∅
    · rw [hZe]; simp
    -- Find nonzero G i0 with totalDegree k ≥ 1
    have hex0 : ∃ i0, G i0 ≠ 0 := by
      by_contra hall; push Not at hall
      have hU : Z = Set.univ := by rw [hZ_eq]; ext x; simp [hall]
      rw [hU] at hZ_fin
      have : (Set.univ : Set (Fin (s + 2) → ℂ)).Infinite :=
        Set.infinite_univ_iff.mpr (Infinite.of_injective (fun c : ℂ => fun _ => c)
          (fun a b h => congr_fun h 0))
      exact this hZ_fin
    rcases hex0 with ⟨i0, hi0⟩
    set k := (G i0).totalDegree
    by_cases hk0 : k = 0
    · -- Constant nonzero polynomial => Z = ∅
      rcases Set.nonempty_iff_ne_empty.mpr hZe with ⟨z, hz⟩
      have hg_const : G i0 = C ((G i0).coeff 0) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp
        · rw [coeff_C, if_neg (Ne.symm hd)]
          by_contra hne
          have hle := le_trans (le_sup (f := fun e : Fin (s + 2) →₀ ℕ => e.sum (fun _ v => v))
            (mem_support_iff.mpr hne)) (le_of_eq hk0)
          have h0f : d.sum (fun _ v => v) = 0 := Nat.eq_zero_of_le_zero hle
          rw [Finsupp.sum_fintype _ _ (by simp)] at h0f
          exact hd (by ext j; exact (Finset.sum_eq_zero_iff.mp h0f) j (mem_univ j))
      have h0 : (G i0).coeff 0 = 0 := by
        have := (hZ_eq ▸ hz) i0; rw [hg_const, eval_C] at this; exact this
      rw [h0, map_zero] at hg_const
      exact absurd hg_const hi0
    have hk_pos : 1 ≤ k := by omega
    have hk_le_D : k ≤ D := hdeg i0
    -- Choose generic direction v, linear equiv e with e(last) = v
    rcases exists_good_direction' (s := s + 1) (by omega) hi0 hk_pos hZ_fin with
      ⟨v, hv_ne, hv_hom, hv_sep⟩
    rcases exists_linEquiv_last v hv_ne with ⟨e, he_last⟩
    let G' : Fin m → MvPolynomial (Fin (s + 2)) ℂ := fun i => linAlgHom e.toLinearMap (G i)
    let Z' : Set (Fin (s + 2) → ℂ) := e ⁻¹' Z
    have hZ'_eq : Z' = {t | ∀ i, eval t (G' i) = 0} := by
      ext t; simp [Z', G', hZ_eq, eval_linAlgHom]
    have hZ'_fin : Z'.Finite := hZ_fin.preimage e.injective.injOn
    have hZ'_card : Z'.ncard = Z.ncard := by
      have hset : Z' = e.symm '' Z := by
        ext t; simp only [Z', Set.mem_preimage, Set.mem_image]
        exact ⟨fun ht => ⟨e t, ht, e.symm_apply_apply t⟩,
               fun ⟨z, hz, hzt⟩ => by rw [← hzt, e.apply_symm_apply]; exact hz⟩
      rw [hset]
      exact Set.ncard_image_of_injective Z e.symm.injective
    have hdeg' : ∀ i, (G' i).totalDegree ≤ D := fun i =>
      by rw [totalDegree_linAlgHom_eq]; exact hdeg i
    have hdeg0' : (G' i0).totalDegree = k := totalDegree_linAlgHom_eq e (G i0)
    set c := (G' i0).coeff (Finsupp.single (Fin.last (s + 1)) k)
    have hc_ne : c ≠ 0 := by
      dsimp [c, G']
      have := coeff_top_linAlgHom_last e v he_last (G i0)
      rwa [this]
    -- Monic polynomial f(y, t) = c⁻¹ * G' i0 (y, t)
    let fPoly : Polynomial (MvPolynomial (Fin (s + 1)) ℂ) :=
      Polynomial.C (C c⁻¹) * toLastPoly (G' i0)
    let b : Fin k → MvPolynomial (Fin (s + 1)) ℂ := fun i => fPoly.coeff i.val
    have hb_deg : ∀ i : Fin k, (b i).totalDegree + i.val ≤ k := fun i => by
      dsimp [b, fPoly]; rw [Polynomial.coeff_C_mul]
      have hle := toLastPoly_coeff_deg_le' (G' i0) (le_of_eq hdeg0') (le_of_lt i.isLt)
      have hmul_le : (C c⁻¹ * (toLastPoly (G' i0)).coeff i.val).totalDegree ≤
          ((toLastPoly (G' i0)).coeff i.val).totalDegree :=
        le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, zero_add])
      exact le_trans (Nat.add_le_add_right hmul_le _) hle
    have hf_monic : fPoly = Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (b i) * Polynomial.X ^ i.val := by
      ext j
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
      by_cases hjk : j < k
      · rw [if_neg (by omega), zero_add,
            sum_eq_single ⟨j, hjk⟩ (fun i _ hi => by
              rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hi (Fin.ext h.symm))])
              (fun h => absurd (mem_univ _) h),
            Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · by_cases hje : j = k
        · subst hje
          rw [if_pos rfl, sum_eq_zero fun i _ => by
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)], add_zero]
          dsimp [fPoly]; rw [Polynomial.coeff_C_mul, ← hdeg0', toLastPoly_top_coeff, hdeg0', ← map_mul]
          rw [show (G' i0).coeff (Finsupp.single (Fin.last (s + 1)) k) = c from rfl,
              inv_mul_cancel₀ hc_ne, map_one]
        · rw [if_neg hje, zero_add, sum_eq_zero fun i _ => by
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]]
          dsimp [fPoly]; rw [Polynomial.coeff_C_mul, toLastPoly_coeff_eq_zero_of_gt (G' i0) (by omega), mul_zero, MvPolynomial.coeff_zero]
    -- Lift to coefficient ring R = MvPolynomial (Fin m) (MvPolynomial (Fin (s + 1)) ℂ)
    let R := MvPolynomial (Fin m) (MvPolynomial (Fin (s + 1)) ℂ)
    let ι : MvPolynomial (Fin (s + 1)) ℂ →+* R := MvPolynomial.C
    let C0 : Matrix (Fin k) (Fin k) R := compMat k (fun i => ι (b i))
    let a : Fin (D + 1) → R := fun d =>
      ∑ i : Fin m, X i * ι ((toLastPoly (G' i)).coeff d.val)
    let M : Matrix (Fin k) (Fin k) R := ∑ d : Fin (D + 1), a d • (C0 ^ d.val)
    let Res : R := M.det
    -- Degree bound in y-variables for every coefficient of Res
    have hcoeff_deg : ∀ α : Fin m →₀ ℕ, (Res.coeff α).totalDegree ≤ k * D := by
      -- Work in the graded view: every entry M_{i, j} has y-coeff degree + i ≤ D + j
      have hM_deg : ∀ (i j : Fin k) (α : Fin m →₀ ℕ),
          (M i j).coeff α = 0 ∨ ((M i j).coeff α).totalDegree + i.val ≤ D + j.val := by
        intro i j α
        have hM_eq : (M i j).coeff α =
            ∑ d : Fin (D + 1), ((a d).coeff α) * (compMat k b ^ d.val) i j := by
          dsimp [M]; rw [Matrix.sum_apply, coeff_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul]
          have hpow_map : (C0 ^ d.val) i j = ι ((compMat k b ^ d.val) i j) := by
            have hmp : ∀ e : ℕ, C0 ^ e = (compMat k b ^ e).map ι := fun e => by
              induction e with
              | zero => ext r c'; simp [Matrix.one_apply]
              | succ e ihe =>
                rw [pow_succ, pow_succ, ihe, Matrix.map_mul]; congr 1
                ext r c'; simp only [C0, compMat, Matrix.map_apply, Matrix.of_apply, map_add,
                  apply_ite ι, map_one, map_zero, map_neg]
            rw [hmp]; rfl
          rw [hpow_map]
          change coeff α (a d * MvPolynomial.C ((compMat k b ^ d.val) i j)) = _
          rw [mul_comm, coeff_C_mul, mul_comm]
        have hterm : ∀ d : Fin (D + 1),
            ((a d).coeff α) * (compMat k b ^ d.val) i j = 0 ∨
            (((a d).coeff α) * (compMat k b ^ d.val) i j).totalDegree + i.val ≤ D + j.val := by
          intro d
          rcases compMat_pow_deg_le b hb_deg d.val i j with h0 | hle
          · left; simp [h0]
          · have ha_deg : ((a d).coeff α).totalDegree ≤ D - d.val := by
              dsimp [a]; rw [coeff_sum]
              refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun l _ => ?_)
              rw [show ι _ = MvPolynomial.C _ from rfl, mul_comm, coeff_C_mul]
              by_cases hα : α = Finsupp.single l 1
              · rw [hα, coeff_X', if_pos rfl, mul_one]
                have := toLastPoly_coeff_deg_le' (G' l) (hdeg' l) (Nat.lt_succ_iff.mp d.isLt)
                omega
              · rw [coeff_X', if_neg (Ne.symm hα), mul_zero, totalDegree_zero]; omega
            right
            have := totalDegree_mul ((a d).coeff α) ((compMat k b ^ d.val) i j)
            omega
        rw [hM_eq]
        by_cases h0 : ∑ d : Fin (D + 1), ((a d).coeff α) * (compMat k b ^ d.val) i j = 0
        · left; exact h0
        · right
          have hi_le : i.val ≤ D + j.val := by
            by_contra hgt
            exact h0 (sum_eq_zero fun d _ => (hterm d).resolve_right (by omega))
          have hsup : (∑ d : Fin (D + 1), ((a d).coeff α) * (compMat k b ^ d.val) i j).totalDegree ≤
              D + j.val - i.val := by
            refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun d _ => ?_)
            rcases hterm d with ht0 | htle
            · simp [ht0]
            · omega
          omega
      -- Helper: for any product of entries of M with row perm σ, every y-coeff has totalDegree ≤ k * D
      have hprod_deg : ∀ (σ : Equiv.Perm (Fin k)) (α : Fin m →₀ ℕ),
          ((∏ i : Fin k, M (σ i) i).coeff α).totalDegree ≤ k * D := by
        intro σ
        have hS : ∀ (S : Finset (Fin k)) (α : Fin m →₀ ℕ),
            (∏ i ∈ S, M (σ i) i).coeff α = 0 ∨
            ((∏ i ∈ S, M (σ i) i).coeff α).totalDegree + ∑ i ∈ S, (σ i).val ≤
              ∑ i ∈ S, (D + i.val) := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty =>
            intro α
            by_cases hα : α = 0
            · subst hα; right; simp [totalDegree_one]
            · left; simp [coeff_one, Ne.symm hα]
          | @insert i S hi ih =>
            intro α
            rw [prod_insert hi, coeff_mul]
            by_cases h0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
                (M (σ i) i).coeff x.1 * (∏ j ∈ S, M (σ j) j).coeff x.2 = 0
            · left; exact h0
            · right
              have hpair : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal α,
                  (M (σ i) i).coeff x.1 * (∏ j ∈ S, M (σ j) j).coeff x.2 = 0 ∨
                  ((M (σ i) i).coeff x.1 * (∏ j ∈ S, M (σ j) j).coeff x.2).totalDegree +
                    ((σ i).val + ∑ j ∈ S, (σ j).val) ≤ (D + i.val) + ∑ j ∈ S, (D + j.val) := by
                intro x _
                rcases hM_deg (σ i) i x.1 with h1 | h1
                · left; simp [h1]
                · rcases ih x.2 with h2 | h2
                  · left; simp [h2]
                  · right
                    have := totalDegree_mul ((M (σ i) i).coeff x.1) ((∏ j ∈ S, M (σ j) j).coeff x.2)
                    omega
              rw [sum_insert hi, sum_insert hi]
              have hsum_le : (σ i).val + ∑ j ∈ S, (σ j).val ≤ (D + i.val) + ∑ j ∈ S, (D + j.val) := by
                by_contra hgt
                exact h0 (sum_eq_zero fun x hx => (hpair x hx).resolve_right (by omega))
              have hsup : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
                  (M (σ i) i).coeff x.1 * (∏ j ∈ S, M (σ j) j).coeff x.2).totalDegree ≤
                  ((D + i.val) + ∑ j ∈ S, (D + j.val)) - ((σ i).val + ∑ j ∈ S, (σ j).val) := by
                refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun x hx => ?_)
                rcases hpair x hx with hp0 | hple
                · simp [hp0]
                · omega
              omega
        intro α
        rcases hS univ α with h0 | hle
        · simp [h0]
        · have hperm : ∑ i : Fin k, (σ i).val = ∑ i : Fin k, i.val :=
            Equiv.sum_comp σ (fun i : Fin k => i.val)
          rw [sum_add_distrib, hperm, sum_const, card_fin, smul_eq_mul] at hle
          omega
      intro α
      dsimp [Res]; rw [Matrix.det_apply, coeff_sum]
      refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun σ _ => ?_)
      have hsign : ((Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin k, M (σ i) i).coeff α =
          (Equiv.Perm.sign σ : ℤ) • ((∏ i : Fin k, M (σ i) i).coeff α) := by
        rw [Units.smul_def, coeff_smul]
      rw [hsign]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, totalDegree_neg, hprod_deg σ α]
    -- Evaluation of Res at any fixed y ∈ ℂ^(s+1) equals ∏_{r=0}^{k-1} g_u(y, t_r)
    have hRes_zero_iff : ∀ y : Fin (s + 1) → ℂ,
        (∀ α ∈ Res.support, eval y (Res.coeff α) = 0) ↔
        ∃ t : ℂ, ∀ i : Fin m, eval (Fin.snoc y t) (G' i) = 0 := by
      intro y
      let evy : R →+* MvPolynomial (Fin m) ℂ := MvPolynomial.map (eval y)
      have hlhs_iff : (∀ α ∈ Res.support, eval y (Res.coeff α) = 0) ↔ evy Res = 0 := by
        constructor
        · intro hall; ext α; dsimp [evy]; rw [coeff_map]; change eval y (Res.coeff α) = 0
          by_cases hα : α ∈ Res.support
          · exact hall α hα
          · rw [notMem_support_iff.mp hα, map_zero]
        · intro h0 α _
          have := congr_arg (coeff α) h0; dsimp [evy] at this; rw [coeff_map] at this; exact this
      rw [hlhs_iff]
      -- Factor f_y(t) = t^k + ∑ b_i(y) t^i over algebraically closed ℂ
      let fy : Polynomial ℂ := fPoly.map (eval y)
      have hlow_deg : (∑ i : Fin k, Polynomial.map (eval y) (Polynomial.C (b i) * Polynomial.X ^ i.val)).natDegree < k := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        have : ∀ i ∈ (univ : Finset (Fin k)),
            (Polynomial.map (eval y) (Polynomial.C (b i) * Polynomial.X ^ i.val)).natDegree ≤ k - 1 := by
          intro i _
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
          have := Polynomial.natDegree_C_mul_X_pow_le (eval y (b i)) i.val
          omega
        exact lt_of_le_of_lt (Finset.sup_le this) (by omega)
      have hfy_monic : fy.Monic := by
        dsimp [fy]; rw [hf_monic, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum]
        refine (Polynomial.monic_X_pow k).add_of_left ?_
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlow_deg)
      have hfy_deg : fy.natDegree = k := by
        dsimp [fy]; rw [hf_monic, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
            Polynomial.natDegree_X_pow]
      have hcard_roots : fy.roots.card = k := by
        rw [← hfy_deg]; exact IsAlgClosed.card_roots_eq_natDegree
      let rlist : List ℂ := fy.roots.toList
      have hlen : rlist.length = k := by simp [rlist, hcard_roots]
      let roots : Fin k → ℂ := fun r => rlist.get (Fin.cast hlen.symm r)
      have hfac : Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (eval y (b i)) * Polynomial.X ^ i.val =
          newtonPoly k roots k := by
        have h1 : Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (eval y (b i)) * Polynomial.X ^ i.val = fy := by
          dsimp [fy]; rw [hf_monic]; simp [Polynomial.map_sum]
        have h2 : newtonPoly k roots k = (fy.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
          unfold newtonPoly
          have hfilt : (univ : Finset (Fin k)).filter (fun r => r.val < k) = univ := by
            ext r; simp [r.isLt]
          rw [hfilt]
          have hml : (fy.roots : Multiset ℂ) = Multiset.ofList rlist := (Multiset.coe_toList _).symm
          rw [hml, Multiset.map_coe, Multiset.prod_coe]
          have : (rlist.map (fun r => Polynomial.X - Polynomial.C r)).prod =
              ∏ r : Fin k, (Polynomial.X - Polynomial.C (roots r)) := by
            rw [← List.prod_ofFn]
            congr 1; apply List.ext_getElem (by simp [hlen])
            intro j hj1 hj2; simp [roots]
          exact this.symm
        rw [h1, h2]
        have hspl := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfy_monic
          (hcard_roots.trans hfy_deg.symm)
        exact hspl.symm
      -- Apply compMat_mul_newton!
      let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (newtonPoly k roots j.val).coeff i.val
      have hCU : compMat k (fun i => eval y (b i)) * U = U * lowerBidiag k roots :=
        compMat_mul_newton (fun i => eval y (b i)) roots hfac
      have hdet_eq : evy Res = ∏ r : Fin k, ∑ i : Fin m, X i * C (eval (Fin.snoc y (roots r)) (G' i)) := by
        let cR : ℂ →+* MvPolynomial (Fin m) ℂ := MvPolynomial.C
        let UR : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℂ) := U.map cR
        let CR : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℂ) :=
          (compMat k (fun i => eval y (b i))).map cR
        let LR : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℂ) := (lowerBidiag k roots).map cR
        let ay : Fin (D + 1) → MvPolynomial (Fin m) ℂ := fun d => evy (a d)
        have hCRU : CR * UR = UR * LR := by
          rw [← Matrix.map_mul, ← Matrix.map_mul, hCU]
        have hpow_comm : ∀ d : ℕ, CR ^ d * UR = UR * LR ^ d := fun d => by
          induction d with
          | zero => simp
          | succ d ih => rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hCRU, Matrix.mul_assoc]
        have hMR : M.map evy = ∑ d : Fin (D + 1), ay d • CR ^ d.val := by
          dsimp [M, ay]
          apply Matrix.ext; intro i j
          rw [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
          congr 1
          have hpow_eq : (C0 ^ d.val).map evy = CR ^ d.val := by
            rw [Matrix.map_pow]; congr 1
            apply Matrix.ext; intro r c'
            simp only [C0, CR, compMat, Matrix.map_apply, Matrix.of_apply, map_add,
              apply_ite evy, apply_ite cR, map_one, map_zero, map_neg]
            have hbc : evy (ι (b r)) = cR (eval y (b r)) := by
              change MvPolynomial.map (eval y) (MvPolynomial.C (b r)) = MvPolynomial.C (eval y (b r))
              exact MvPolynomial.map_C (eval y) (b r)
            rw [hbc]
          exact congr_fun (congr_fun hpow_eq i) j
        have hconj : M.map evy * UR = UR * ∑ d : Fin (D + 1), ay d • LR ^ d.val := by
          rw [hMR, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, hpow_comm d.val]
        have hdetU : UR.det = 1 := by
          rw [show UR.det = cR U.det from (RingHom.map_det cR U).symm, det_newton_eq_one, map_one]
        have hdetM : (M.map evy).det = (∑ d : Fin (D + 1), ay d • LR ^ d.val).det := by
          have := congr_arg Matrix.det hconj
          rw [Matrix.det_mul, Matrix.det_mul, hdetU, mul_one, one_mul] at this
          exact this
        rw [show evy Res = (M.map evy).det from (RingHom.map_det evy M), hdetM,
            det_sum_smul_lowerBidiag_pow roots cR ay]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp [ay, a]
        have hstep : ∑ d : Fin (D + 1),
            evy (∑ i : Fin m, X i * ι ((toLastPoly (G' i)).coeff d.val)) * cR (roots r) ^ d.val =
            ∑ d : Fin (D + 1), ∑ i : Fin m,
              X i * C (eval y ((toLastPoly (G' i)).coeff d.val) * roots r ^ d.val) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hbc : evy (ι ((toLastPoly (G' i)).coeff d.val)) = C (eval y ((toLastPoly (G' i)).coeff d.val)) := by
            change MvPolynomial.map (eval y) (MvPolynomial.C _) = MvPolynomial.C _
            exact MvPolynomial.map_C (eval y) _
          rw [map_mul, MvPolynomial.map_X, hbc, mul_assoc, ← map_pow, ← map_mul]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← map_sum]
        congr 1
        rw [← eval_toLastPoly (G' i) y (roots r), Polynomial.eval_eq_sum_range' (n := D + 1)]
        · rw [← Fin.sum_univ_eq_sum_range]
          exact congr_arg C (Finset.sum_congr rfl fun d _ => by rw [Polynomial.coeff_map, mul_comm])
        · have := Polynomial.natDegree_map_le (f := eval y) (p := toLastPoly (G' i))
          have hdg : (toLastPoly (G' i)).natDegree ≤ D := by
            by_contra hgt; push Not at hgt
            have := toLastPoly_coeff_eq_zero_of_gt (G' i) (lt_of_le_of_lt (hdeg' i) hgt)
            exact absurd this (Polynomial.leadingCoeff_ne_zero.mpr (by
              intro h0; rw [h0] at hgt; simp at hgt))
          omega
      rw [hdet_eq, Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨r, _, hr0⟩
        refine ⟨roots r, fun i => ?_⟩
        have := congr_arg (coeff (Finsupp.single i 1)) hr0
        rw [coeff_sum, coeff_zero] at this
        rw [sum_eq_single i (fun j _ hj => by
            have hne_ij : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h => by
              have := congr_arg (fun f : Fin m →₀ ℕ => f j) h; simp [hj] at this
            rw [mul_comm, coeff_C_mul, coeff_X', if_neg hne_ij, mul_zero])
            (fun h => absurd (mem_univ _) h),
            mul_comm, coeff_C_mul, coeff_X', if_pos rfl, mul_one] at this
        exact this
      · rintro ⟨t, ht⟩
        have hroot : fy.IsRoot t := by
          rw [Polynomial.IsRoot.def]; dsimp [fy]
          have hev_f : Polynomial.eval t (fPoly.map (eval y)) = c⁻¹ * eval (Fin.snoc y t) (G' i0) := by
            dsimp [fPoly]; rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
              Polynomial.eval_C, eval_C, eval_toLastPoly]
          rw [hev_f, ht i0, mul_zero]
        have ht_mem : t ∈ fy.roots := (Polynomial.mem_roots hfy_monic.ne_zero).mpr hroot
        have ht_list : t ∈ rlist := Multiset.mem_toList.mpr ht_mem
        rcases List.mem_iff_get.mp ht_list with ⟨r0, hr0⟩
        refine ⟨Fin.cast hlen r0, mem_univ _, ?_⟩
        have hreq : roots (Fin.cast hlen r0) = t := by simpa [roots] using hr0
        rw [hreq]
        refine sum_eq_zero fun i _ => ?_
        rw [ht i, map_zero, mul_zero]
    -- Apply IH to projection π(Z') in ℂ^(s+1) defined by {Res.coeff α | α ∈ Res.support}
    let idxList := Res.support.toList
    let H : Fin idxList.length → MvPolynomial (Fin (s + 1)) ℂ :=
      fun j => Res.coeff (idxList.get j)
    let π : (Fin (s + 2) → ℂ) → Fin (s + 1) → ℂ := fun z i => z (Fin.castSucc i)
    let Zproj : Set (Fin (s + 1) → ℂ) := π '' Z'
    have hZproj_eq : Zproj = {y | ∀ j, eval y (H j) = 0} := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        have hsnoc : Fin.snoc (π z) (z (Fin.last (s + 1))) = z := Fin.snoc_init_self z
        have hex : ∃ t, ∀ i, eval (Fin.snoc (π z) t) (G' i) = 0 :=
          ⟨z (Fin.last (s + 1)), fun i => by rw [hsnoc]; exact (hZ'_eq ▸ hz) i⟩
        have hall := (hRes_zero_iff (π z)).mpr hex
        intro j; exact hall _ (Multiset.mem_toList.mp (List.get_mem idxList j))
      · intro hall
        have hall' : ∀ α ∈ Res.support, eval y (Res.coeff α) = 0 := by
          intro α hα
          rcases List.mem_iff_get.mp (Multiset.mem_toList.mpr hα) with ⟨j, rfl⟩
          exact hall j
        rcases (hRes_zero_iff y).mp hall' with ⟨t, ht⟩
        refine ⟨Fin.snoc y t, by rw [hZ'_eq]; exact ht, by ext i; simp [π]⟩
    have hπ_inj : Set.InjOn π Z' := by
      intro z1 hz1 z2 hz2 heq
      by_contra hne
      have hsub : z1 - z2 = (z1 (Fin.last (s + 1)) - z2 (Fin.last (s + 1))) • Pi.single (Fin.last (s + 1)) 1 := by
        ext i; refine Fin.lastCases (by simp) (fun j => ?_) i
        have := congr_fun heq j; simp [π] at this; simp [this, Ne.symm (Fin.castSucc_ne_last _)]
      have hmap : e z1 - e z2 = (z1 (Fin.last (s + 1)) - z2 (Fin.last (s + 1))) • v := by
        rw [← map_sub, hsub, map_smul, he_last]
      exact hv_sep (e z1) hz1 (e z2) hz2 (fun h => hne (e.injective h)) ⟨_, hmap⟩
    have hih := card_common_zeros_le (s + 1) (k * D) idxList.length H
      (fun j => hcoeff_deg (idxList.get j)) Zproj hZproj_eq (hZ'_fin.image π)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hih
    calc Z.ncard = Z'.ncard := hZ'_card.symm
      _ = Zproj.ncard := (Set.ncard_image_of_injOn hπ_inj).symm
      _ ≤ (k * D) ^ (2 ^ s) := hih
      _ ≤ (D * D) ^ (2 ^ s) := Nat.pow_le_pow_left (Nat.mul_le_mul_right D hk_le_D) _
      _ = D ^ (2 ^ (s + 1)) := by rw [← sq, ← pow_mul, ← pow_succ']

/-! ## Helper: Part 4 (`r = 4, d = 2`) -/

private lemma eval_line_aeval {s : ℕ} (z0 v : Fin s → ℂ) (t : ℂ) (g : MvPolynomial (Fin s) ℂ) :
    Polynomial.eval t
      (aeval (fun i => Polynomial.C (z0 i) + Polynomial.C (v i) * Polynomial.X) g) =
      eval (z0 + t • v) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp, aeval_X, eval_X,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma card_inter_line_le {s D : ℕ} {G : Set (MvPolynomial (Fin s) ℂ)}
    (hdeg : ∀ g ∈ G, g.totalDegree ≤ D)
    {Z : Set (Fin s → ℂ)} (hZ_eq : Z = {x | ∀ g ∈ G, eval x g = 0}) (hZ_fin : Z.Finite)
    {z0 v : Fin s → ℂ} (hv : v ≠ 0) :
    (Z ∩ Set.range (fun t : ℂ => z0 + t • v)).ncard ≤ D := by
  let L : ℂ → Fin s → ℂ := fun t => z0 + t • v
  have hL_inj : Function.Injective L := by
    intro t1 t2 h
    have hex : ∃ i, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    have := congr_fun h i; simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi (add_left_cancel this)
  have hex_g : ∃ g ∈ G, aeval (fun i => Polynomial.C (z0 i) + Polynomial.C (v i) * Polynomial.X) g ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : Set.range L ⊆ Z := by
      rintro _ ⟨t, rfl⟩; rw [hZ_eq]; intro g hg
      have h0 := congr_arg (Polynomial.eval t) (hall g hg)
      rwa [eval_line_aeval z0 v t g, Polynomial.eval_zero] at h0
    exact (Set.infinite_range_of_injective hL_inj) (hZ_fin.subset hsub)
  rcases hex_g with ⟨g, hgG, hne⟩
  let q : Polynomial ℂ := aeval (fun i => Polynomial.C (z0 i) + Polynomial.C (v i) * Polynomial.X) g
  have hq_deg : q.natDegree ≤ D := by
    have hgen : ∀ p : MvPolynomial (Fin s) ℂ,
        (aeval (fun i => Polynomial.C (z0 i) + Polynomial.C (v i) * Polynomial.X) p).natDegree ≤
          p.totalDegree := fun p => by
      rw [aeval_def, eval₂_eq']
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun d hd => ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hsum : ∑ i ∈ univ, ((Polynomial.C (z0 i) + Polynomial.C (v i) * Polynomial.X) ^ d i).natDegree ≤
          ∑ i ∈ univ, d i := sum_le_sum fun i _ =>
        le_trans Polynomial.natDegree_pow_le (by
          have hl : (Polynomial.C (z0 i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp)
              (le_trans Polynomial.natDegree_mul_le (by simp)))
          nlinarith)
      refine le_trans hsum ?_
      calc ∑ i : Fin s, d i = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
        _ ≤ p.totalDegree := le_sup (f := fun e : Fin s →₀ ℕ => e.sum (fun _ e => e)) hd
    exact le_trans (hgen g) (hdeg g hgG)
  have hsub : Z ∩ Set.range L ⊆ L '' (q.roots.toFinset : Set ℂ) := by
    rintro x ⟨hxZ, t, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    have hev : Polynomial.eval t q = eval (L t) g := eval_line_aeval z0 v t g
    rw [hev]; exact (hZ_eq ▸ hxZ) g hgG
  calc (Z ∩ Set.range L).ncard
      ≤ (L '' (q.roots.toFinset : Set ℂ)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (q.roots.toFinset : Set ℂ).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = q.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ D := hq_deg

private lemma card_inter_linear_eq_zero_le {G : Submodule ℂ (MvPolynomial (Fin 2) ℂ)}
    (hdeg : ∀ g ∈ G, g.totalDegree ≤ 2)
    {Z : Set (Fin 2 → ℂ)} (hZ_eq : Z = {x | ∀ g ∈ G, eval x g = 0}) (hZ_fin : Z.Finite)
    {a0 a1 c : ℂ} (hne : a0 ≠ 0 ∨ a1 ≠ 0) :
    (Z ∩ {x : Fin 2 → ℂ | c + a0 * x 0 + a1 * x 1 = 0}).ncard ≤ 2 := by
  by_cases hE : (Z ∩ {x : Fin 2 → ℂ | c + a0 * x 0 + a1 * x 1 = 0}) = ∅
  · rw [hE]; simp
  rcases Set.nonempty_iff_ne_empty.mpr hE with ⟨z0, _, hz0_lin⟩
  let v : Fin 2 → ℂ := ![-a1, a0]
  have hv_ne : v ≠ 0 := fun hv0 => by
    have h0 := congr_fun hv0 0; have h1 := congr_fun hv0 1
    simp [v] at h0 h1; exact hne.elim (fun h => h h1) (fun h => h h0)
  have hsub : Z ∩ {x | c + a0 * x 0 + a1 * x 1 = 0} ⊆
      Z ∩ Set.range (fun t : ℂ => z0 + t • v) := by
    rintro z ⟨hzZ, hz_lin⟩
    refine ⟨hzZ, ?_⟩
    have h0 : a0 * (z 0 - z0 0) + a1 * (z 1 - z0 1) = 0 := by
      calc a0 * (z 0 - z0 0) + a1 * (z 1 - z0 1)
          = (c + a0 * z 0 + a1 * z 1) - (c + a0 * z0 0 + a1 * z0 1) := by ring
        _ = 0 - 0 := by rw [hz_lin, hz0_lin]
        _ = 0 := sub_self 0
    rcases hne with ha0 | ha1
    · refine ⟨(z 1 - z0 1) / a0, ?_⟩
      ext i; fin_cases i
      · change z0 0 + (z 1 - z0 1) / a0 * (-a1) = z 0
        have h' : (z 1 - z0 1) / a0 * (-a1) = z 0 - z0 0 := by
          field_simp [ha0]; linear_combination -h0
        rw [h']; ring
      · change z0 1 + (z 1 - z0 1) / a0 * a0 = z 1
        rw [div_mul_cancel₀ _ ha0, add_sub_cancel]
    · refine ⟨-(z 0 - z0 0) / a1, ?_⟩
      ext i; fin_cases i
      · change z0 0 + -(z 0 - z0 0) / a1 * (-a1) = z 0
        rw [div_mul_eq_mul_div, neg_mul_neg, mul_div_cancel_right₀ _ ha1, add_sub_cancel]
      · change z0 1 + -(z 0 - z0 0) / a1 * a0 = z 1
        have h' : -(z 0 - z0 0) / a1 * a0 = z 1 - z0 1 := by
          field_simp [ha1]; linear_combination -h0
        rw [h']; ring
  calc _ ≤ (Z ∩ Set.range (fun t : ℂ => z0 + t • v)).ncard :=
        Set.ncard_le_ncard hsub (hZ_fin.inter_of_left _)
    _ ≤ 2 := card_inter_line_le hdeg hZ_eq hZ_fin hv_ne

private lemma card_two_quadrics_le_four {G : Submodule ℂ (MvPolynomial (Fin 2) ℂ)}
    [Module.Finite ℂ G]
    (hdeg : ∀ g ∈ G, g.totalDegree ≤ 2) (hdim : 2 ≤ Module.finrank ℂ G)
    {Z : Set (Fin 2 → ℂ)} (hZ_eq : Z = {x | ∀ g ∈ G, eval x g = 0}) (hZ_fin : Z.Finite) :
    Z.ncard ≤ 4 := by
  by_cases hZe : Z = ∅
  · rw [hZe]; simp
  by_cases hlin : ∃ g ∈ G, g ≠ 0 ∧ g.totalDegree ≤ 1
  · rcases hlin with ⟨g, hgG, hgne, hgd⟩
    have hg_eq : g = C (g.coeff 0) + C (g.coeff (Finsupp.single 0 1)) * X 0 +
        C (g.coeff (Finsupp.single 1 1)) * X 1 := by
      ext d; simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X']
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hds0 : d = Finsupp.single 0 1
        · subst hds0
          have h01 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
            intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
          simp [h01, hd0, Ne.symm hd0]
        · by_cases hds1 : d = Finsupp.single 1 1
          · subst hds1
            have h10 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
              intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
            simp [h10, hd0, Ne.symm hd0]
          · simp [hd0, Ne.symm hd0, hds0, Ne.symm hds0, hds1, Ne.symm hds1]
            by_contra hne
            have hle := le_trans (le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e))
              (mem_support_iff.mpr hne)) hgd
            rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
            have : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
            rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact hd0 (by ext i; fin_cases i <;> simp [h0, h1])
            · exact hds0 (by ext i; fin_cases i <;> simp [h0, h1])
            · exact hds1 (by ext i; fin_cases i <;> simp [h0, h1])
    have hcoeff_ne : g.coeff (Finsupp.single 0 1) ≠ 0 ∨ g.coeff (Finsupp.single 1 1) ≠ 0 := by
      by_contra hboth; push Not at hboth
      rcases Set.nonempty_iff_ne_empty.mpr hZe with ⟨z, hz⟩
      have hc0 : g.coeff 0 = 0 := by
        have := (hZ_eq ▸ hz) g hgG; rw [hg_eq, hboth.1, hboth.2] at this; simpa using this
      exact hgne (by rw [hg_eq, hc0, hboth.1, hboth.2]; simp)
    have hsub : Z ⊆ Z ∩ {x | g.coeff 0 + g.coeff (Finsupp.single 0 1) * x 0 +
        g.coeff (Finsupp.single 1 1) * x 1 = 0} := fun z hz =>
      ⟨hz, by have := (hZ_eq ▸ hz) g hgG; rw [hg_eq] at this; simpa using this⟩
    calc Z.ncard ≤ _ := Set.ncard_le_ncard hsub (hZ_fin.inter_of_left _)
      _ ≤ 2 := card_inter_linear_eq_zero_le hdeg hZ_eq hZ_fin hcoeff_ne
      _ ≤ 4 := by omega
  · push Not at hlin
    -- Pick linearly independent g1, g2 ∈ G
    let b := Module.finBasis ℂ G
    have hi0 : 0 < Module.finrank ℂ G := by omega
    have hi1 : 1 < Module.finrank ℂ G := by omega
    let g1 := (b ⟨0, hi0⟩).val
    let g2 := (b ⟨1, hi1⟩).val
    have hg1G : g1 ∈ G := (b ⟨0, hi0⟩).property
    have hg2G : g2 ∈ G := (b ⟨1, hi1⟩).property
    have hg1_ne : g1 ≠ 0 := fun h => b.ne_zero ⟨0, hi0⟩ (Subtype.ext h)
    have hg1_deg : g1.totalDegree = 2 := by
      have := hdeg g1 hg1G; have := hlin g1 hg1G hg1_ne; omega
    -- Generic linear change of coordinates
    rcases exists_good_direction' (s := 1) (by omega) hg1_ne (by omega) hZ_fin with
      ⟨v, hv_ne, hv_hom, hv_sep⟩
    rcases exists_linEquiv_last v hv_ne with ⟨e, he_last⟩
    let G' : Submodule ℂ (MvPolynomial (Fin 2) ℂ) := G.map (linAlgHom e.toLinearMap).toLinearMap
    let Z' : Set (Fin 2 → ℂ) := e ⁻¹' Z
    have hZ'_eq : Z' = {t | ∀ g ∈ G', eval t g = 0} := by
      ext t; simp [Z', G', hZ_eq, eval_linAlgHom]
    have hZ'_fin : Z'.Finite := hZ_fin.preimage e.injective.injOn
    have hZ'_card : Z'.ncard = Z.ncard := by
      have hset : Z' = e.symm '' Z := by
        ext t; simp only [Z', Set.mem_preimage, Set.mem_image]
        exact ⟨fun ht => ⟨e t, ht, e.symm_apply_apply t⟩,
               fun ⟨z, hz, hzt⟩ => by rw [← hzt, e.apply_symm_apply]; exact hz⟩
      rw [hset]
      exact Set.ncard_image_of_injective Z e.symm.injective
    have hdeg' : ∀ g ∈ G', g.totalDegree ≤ 2 := by
      rintro _ ⟨g, hg, rfl⟩; rw [show (linAlgHom e.toLinearMap).toLinearMap g = linAlgHom e.toLinearMap g from rfl,
        totalDegree_linAlgHom_eq]; exact hdeg g hg
    have hlin' : ∀ g ∈ G', g ≠ 0 → 2 ≤ g.totalDegree := by
      rintro _ ⟨g, hg, rfl⟩ hne
      have hg_ne : g ≠ 0 := fun h0 => hne (by simp [h0])
      rw [show (linAlgHom e.toLinearMap).toLinearMap g = linAlgHom e.toLinearMap g from rfl,
        totalDegree_linAlgHom_eq]; exact hlin g hg hg_ne
    let g1' := linAlgHom e.toLinearMap g1
    let g2' := linAlgHom e.toLinearMap g2
    have hg1'G : g1' ∈ G' := ⟨g1, hg1G, rfl⟩
    have hg2'G : g2' ∈ G' := ⟨g2, hg2G, rfl⟩
    set c1 := g1'.coeff (Finsupp.single (Fin.last 1) 2)
    have hc1_ne : c1 ≠ 0 := by
      have hct := coeff_top_linAlgHom_last e v he_last g1
      rw [hg1_deg] at hct
      change (linAlgHom e.toLinearMap g1).coeff (Finsupp.single (Fin.last 1) 2) ≠ 0
      rw [hct]; rwa [hg1_deg] at hv_hom
    -- Monic f1 = c1⁻¹ g1' = Y^2 + b1(X) Y + b0(X), and f2 = g2' - c2 * f1 = r1(X) Y + r0(X)
    let f1 : MvPolynomial (Fin 2) ℂ := C c1⁻¹ * g1'
    have hf1G : f1 ∈ G' := by
      dsimp [f1]; rw [← smul_eq_C_mul]; exact G'.smul_mem c1⁻¹ hg1'G
    let c2 := g2'.coeff (Finsupp.single (Fin.last 1) 2)
    let f2 : MvPolynomial (Fin 2) ℂ := g2' - C c2 * f1
    have hf2G : f2 ∈ G' := by
      dsimp [f2]; rw [← smul_eq_C_mul]; exact G'.sub_mem hg2'G (G'.smul_mem c2 hf1G)
    have hf2_ne : f2 ≠ 0 := by
      intro h0
      have hrel : g2' = C (c2 * c1⁻¹) * g1' := by
        dsimp [f2, f1] at h0; rw [← mul_assoc, ← map_mul] at h0; exact sub_eq_zero.mp h0
      have horig : g2 = (c2 * c1⁻¹) • g1 := by
        have hlin_eq := congr_arg (linAlgHom e.symm.toLinearMap) hrel
        rw [map_mul, linAlgHom_comp_symm, linAlgHom_comp_symm] at hlin_eq
        simpa [linAlgHom, Algebra.smul_def] using hlin_eq
      have hsub : (1 : ℂ) • b ⟨1, hi1⟩ + (-(c2 * c1⁻¹)) • b ⟨0, hi0⟩ = 0 := by
        apply Subtype.ext
        change (1 : ℂ) • g2 + (-(c2 * c1⁻¹)) • g1 = 0
        rw [one_smul, neg_smul, horig, add_neg_cancel]
      have hsum : ∑ i ∈ ({⟨0, hi0⟩, ⟨1, hi1⟩} : Finset (Fin (Module.finrank ℂ G))),
          (if i = ⟨1, hi1⟩ then (1 : ℂ) else -(c2 * c1⁻¹)) • b i = 0 := by
        rw [sum_pair (by intro h; have := congr_arg Fin.val h; dsimp at this; omega :
            (⟨0, hi0⟩ : Fin (Module.finrank ℂ G)) ≠ ⟨1, hi1⟩)]
        rw [if_neg (by intro h; have := congr_arg Fin.val h; dsimp at this; omega),
            if_pos rfl, add_comm]
        exact hsub
      have h10 := linearIndependent_iff'.mp b.linearIndependent _ _ hsum ⟨1, hi1⟩ (by simp)
      rw [if_pos rfl] at h10
      exact one_ne_zero h10
    -- Extract univariate coeff polys in Polynomial ℂ via MvPolynomial.aeval
    let conv : Polynomial (MvPolynomial (Fin 1) ℂ) →+* Polynomial (Polynomial ℂ) :=
      Polynomial.mapRingHom (aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom
    let P1 := conv (toLastPoly f1)
    let P2 := conv (toLastPoly f2)
    have hP_eval : ∀ (p : MvPolynomial (Fin 2) ℂ) (x y : ℂ),
        Polynomial.eval y ((conv (toLastPoly p)).map (Polynomial.evalRingHom x)) = eval ![x, y] p := by
      intro p x y
      have hsnoc : Fin.snoc (fun _ : Fin 1 => x) y = ![x, y] := by
        ext i; fin_cases i <;> rfl
      rw [← hsnoc, ← eval_toLastPoly p (fun _ : Fin 1 => x) y]
      congr 1; dsimp [conv]; rw [Polynomial.map_map]
      have hcomp_eq : (Polynomial.evalRingHom x).comp
          (aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom =
          (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun _ : Fin 1 => x)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; fin_cases i; simp
      exact congr_arg (fun f => Polynomial.map f (toLastPoly p)) hcomp_eq
    have hdeg_conv : ∀ (q : MvPolynomial (Fin 1) ℂ),
        (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) q).natDegree ≤ q.totalDegree := fun q => by
      rw [aeval_def, eval₂_eq']
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun d hd => ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      have : ∏ _j : Fin 1, (Polynomial.X : Polynomial ℂ) ^ d _j = Polynomial.X ^ d 0 := by simp
      rw [this, Polynomial.natDegree_X_pow]
      calc d 0 = ∑ j : Fin 1, d j := by simp
        _ = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
        _ ≤ q.totalDegree := le_sup (f := fun e : Fin 1 →₀ ℕ => e.sum (fun _ e => e)) hd
    let b1 := P1.coeff 1
    let b0 := P1.coeff 0
    let r1 := P2.coeff 1
    let r0 := P2.coeff 0
    have hf1_deg : f1.totalDegree ≤ 2 :=
      le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, zero_add]; exact hdeg' g1' hg1'G)
    have hf2_deg : f2.totalDegree ≤ 2 := hdeg' f2 hf2G
    have hb1_deg : b1.natDegree ≤ 1 := by
      dsimp [b1, P1, conv]; rw [Polynomial.coeff_map]
      have h1 := hdeg_conv ((toLastPoly f1).coeff 1)
      have h2 := toLastPoly_coeff_deg_le' f1 hf1_deg (by omega : 1 ≤ 2)
      exact le_trans h1 (by omega)
    have hb0_deg : b0.natDegree ≤ 2 := by
      dsimp [b0, P1, conv]; rw [Polynomial.coeff_map]
      have h1 := hdeg_conv ((toLastPoly f1).coeff 0)
      have h2 := toLastPoly_coeff_deg_le' f1 hf1_deg (by omega : 0 ≤ 2)
      exact le_trans h1 (by omega)
    have hr1_deg : r1.natDegree ≤ 1 := by
      dsimp [r1, P2, conv]; rw [Polynomial.coeff_map]
      have h1 := hdeg_conv ((toLastPoly f2).coeff 1)
      have h2 := toLastPoly_coeff_deg_le' f2 hf2_deg (by omega : 1 ≤ 2)
      exact le_trans h1 (by omega)
    have hr0_deg : r0.natDegree ≤ 2 := by
      dsimp [r0, P2, conv]; rw [Polynomial.coeff_map]
      have h1 := hdeg_conv ((toLastPoly f2).coeff 0)
      have h2 := toLastPoly_coeff_deg_le' f2 hf2_deg (by omega : 0 ≤ 2)
      exact le_trans h1 (by omega)
    have hf1_eval : ∀ x y : ℂ, eval ![x, y] f1 = y ^ 2 + b1.eval x * y + b0.eval x := by
      intro x y; rw [← hP_eval f1 x y, Polynomial.eval_eq_sum_range' (n := 3)]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, zero_add, pow_zero, mul_one,
          pow_one]
        have hP1_2 : P1.coeff 2 = 1 := by
          dsimp [P1, conv, f1]; rw [Polynomial.coeff_map, show toLastPoly (C c1⁻¹ * g1') =
            Polynomial.C (C c1⁻¹) * toLastPoly g1' by simp [toLastPoly], Polynomial.coeff_C_mul]
          have hg1'_deg : g1'.totalDegree = 2 := by dsimp [g1']; rw [totalDegree_linAlgHom_eq, hg1_deg]
          rw [← hg1'_deg, toLastPoly_top_coeff, hg1'_deg, ← map_mul,
              show g1'.coeff (Finsupp.single (Fin.last 1) 2) = c1 from rfl,
              inv_mul_cancel₀ hc1_ne, map_one, map_one]
        change (P1.coeff 0).eval x + (P1.coeff 1).eval x * y + (P1.coeff 2).eval x * y ^ 2 = _
        rw [hP1_2, Polynomial.eval_one, one_mul]; ring
      · have hle_map := Polynomial.natDegree_map_le (f := Polynomial.evalRingHom x) (p := P1)
        have hP1_deg : P1.natDegree ≤ 2 := by
          by_contra hgt; push Not at hgt
          have h0 : P1.coeff P1.natDegree = 0 := by
            change (Polynomial.map (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))).toRingHom (toLastPoly f1)).coeff P1.natDegree = 0
            rw [Polynomial.coeff_map,
              toLastPoly_coeff_eq_zero_of_gt f1 (lt_of_le_of_lt hf1_deg hgt), map_zero]
          have hne_P1 : P1 ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hgt; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hne_P1 (by rw [Polynomial.leadingCoeff]; exact h0)
        exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_map_le) hP1_deg) (by decide)
    have hf2_eval : ∀ x y : ℂ, eval ![x, y] f2 = r1.eval x * y + r0.eval x := by
      intro x y; rw [← hP_eval f2 x y, Polynomial.eval_eq_sum_range' (n := 3)]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, zero_add, pow_zero, mul_one,
          pow_one]
        have hP2_2 : P2.coeff 2 = 0 := by
          dsimp [P2, conv, f2]
          rw [Polynomial.coeff_map, map_sub, Polynomial.coeff_sub,
              show toLastPoly (C c2 * f1) = Polynomial.C (C c2) * toLastPoly f1 by simp [toLastPoly],
              Polynomial.coeff_C_mul]
          have hg2'_2 : (toLastPoly g2').coeff 2 = C c2 := by
            by_cases hd2 : g2'.totalDegree = 2
            · rw [← hd2, toLastPoly_top_coeff, hd2]
            · have hd_lt : g2'.totalDegree < 2 := lt_of_le_of_ne (hdeg' g2' hg2'G) hd2
              rw [toLastPoly_coeff_eq_zero_of_gt g2' hd_lt]
              have hc20 : c2 = 0 := by
                dsimp [c2]; by_contra hne
                have hle_deg := le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e))
                  (mem_support_iff.mpr hne)
                have hsum_single : (Finsupp.single (1 : Fin 2) 2).sum (fun _ e => e) = 2 :=
                  sum_deg_single 1 2
                change (Finsupp.single (1 : Fin 2) 2).sum (fun _ e => e) ≤ g2'.totalDegree at hle_deg
                rw [hsum_single] at hle_deg; omega
              rw [hc20, map_zero]
          have hf1_2 : (toLastPoly f1).coeff 2 = 1 := by
            dsimp [f1]; rw [show toLastPoly (C c1⁻¹ * g1') =
              Polynomial.C (C c1⁻¹) * toLastPoly g1' by simp [toLastPoly], Polynomial.coeff_C_mul]
            have hg1'_deg : g1'.totalDegree = 2 := by dsimp [g1']; rw [totalDegree_linAlgHom_eq, hg1_deg]
            rw [← hg1'_deg, toLastPoly_top_coeff, hg1'_deg, ← map_mul,
                show g1'.coeff (Finsupp.single (Fin.last 1) 2) = c1 from rfl,
                inv_mul_cancel₀ hc1_ne, map_one]
          rw [hg2'_2, hf1_2, mul_one, sub_self, map_zero]
        change (P2.coeff 0).eval x + (P2.coeff 1).eval x * y + (P2.coeff 2).eval x * y ^ 2 = _
        rw [hP2_2, Polynomial.eval_zero, zero_mul, add_zero]; ring
      · have hle_map := Polynomial.natDegree_map_le (f := Polynomial.evalRingHom x) (p := P2)
        have hP2_deg : P2.natDegree ≤ 2 := by
          by_contra hgt; push Not at hgt
          have h0 : P2.coeff P2.natDegree = 0 := by
            change (Polynomial.map (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))).toRingHom (toLastPoly f2)).coeff P2.natDegree = 0
            rw [Polynomial.coeff_map,
              toLastPoly_coeff_eq_zero_of_gt f2 (lt_of_le_of_lt hf2_deg hgt), map_zero]
          have hne_P2 : P2 ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hgt; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hne_P2 (by rw [Polynomial.leadingCoeff]; exact h0)
        exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_map_le) hP2_deg) (by decide)
    -- Resultant R(X) = r0^2 - r0 * r1 * b1 + r1^2 * b0 (degree ≤ 4)
    let R : Polynomial ℂ := r0 ^ 2 - r0 * r1 * b1 + r1 ^ 2 * b0
    have hR_deg : R.natDegree ≤ 4 := by
      dsimp [R]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans Polynomial.natDegree_pow_le (by omega)
        · exact le_trans Polynomial.natDegree_mul_le (by
            have := Polynomial.natDegree_mul_le (p := r0) (q := r1); omega)
      · exact le_trans Polynomial.natDegree_mul_le (by
          have := Polynomial.natDegree_pow_le (p := r1) (n := 2); omega)
    by_cases hR_ne : R ≠ 0
    · -- Projection (x, y) ↦ x is injective on Z' and lands in roots of R
      let π : (Fin 2 → ℂ) → ℂ := fun z => z 0
      have hπ_inj : Set.InjOn π Z' := by
        intro z1 hz1 z2 hz2 heq
        by_contra hne
        have hsub : z1 - z2 = (z1 1 - z2 1) • Pi.single (Fin.last 1) 1 := by
          ext i; fin_cases i
          · simp [π] at heq; simp [heq]
          · simp
        exact hv_sep (e z1) hz1 (e z2) hz2 (fun h => hne (e.injective h))
          ⟨z1 1 - z2 1, by rw [← map_sub, hsub, map_smul, he_last]⟩
      have hsub : π '' Z' ⊆ (R.roots.toFinset : Set ℂ) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
        have hz_eq : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
        have h1 : eval ![z 0, z 1] f1 = 0 := by rw [← hz_eq]; exact (hZ'_eq ▸ hz) f1 hf1G
        have h2 : eval ![z 0, z 1] f2 = 0 := by rw [← hz_eq]; exact (hZ'_eq ▸ hz) f2 hf2G
        rw [hf1_eval] at h1; rw [hf2_eval] at h2
        dsimp [R]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, π]
        linear_combination (r0.eval (z 0) - r1.eval (z 0) * b1.eval (z 0) - r1.eval (z 0) * z 1) * h2
          + (r1.eval (z 0)) ^ 2 * h1
      calc Z.ncard = Z'.ncard := hZ'_card.symm
        _ = (π '' Z').ncard := (Set.ncard_image_of_injOn hπ_inj).symm
        _ ≤ (R.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = R.roots.toFinset.card := Set.ncard_coe_finset _
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' R
        _ ≤ 4 := hR_deg
    · -- R = 0
      push Not at hR_ne
      have hr1_ne : r1 ≠ 0 := by
        intro hr10; dsimp [R] at hR_ne; rw [hr10] at hR_ne
        have hr00 : r0 = 0 := by
          have : r0 ^ 2 = 0 := by simpa [R] using hR_ne
          exact eq_zero_of_pow_eq_zero this
        apply hf2_ne; apply MvPolynomial.funext; intro z
        have : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
        rw [this, hf2_eval, hr10, hr00]; simp
      by_cases hr1_deg0 : r1.natDegree = 0
      · -- r1 = a ≠ 0 constant: if r0.natDegree ≤ 1 then f2 has totalDegree ≤ 1 (contra hlin'),
        -- else r0.natDegree = 2 forces deg(r0^2) = 4 > deg(r0*r1*b1) ≤ 3 and deg(r1^2*b0) ≤ 2!
        have hr0_le1 : r0.natDegree ≤ 1 := by
          by_contra hgt
          have hr0_2 : r0.natDegree = 2 := by omega
          have hR_4 : R.natDegree = 4 := by
            dsimp [R]
            have hlt1 : (r0 * r1 * b1).natDegree < (r0 ^ 2).natDegree := by
              rw [Polynomial.natDegree_pow, hr0_2]
              have := Polynomial.natDegree_mul_le (p := r0 * r1) (q := b1)
              have := Polynomial.natDegree_mul_le (p := r0) (q := r1)
              omega
            have hlt2 : (r1 ^ 2 * b0).natDegree < (r0 ^ 2 - r0 * r1 * b1).natDegree := by
              rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt1, Polynomial.natDegree_pow, hr0_2]
              have := Polynomial.natDegree_mul_le (p := r1 ^ 2) (q := b0)
              have := Polynomial.natDegree_pow_le (p := r1) (n := 2)
              omega
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt2,
                Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt1,
                Polynomial.natDegree_pow, hr0_2]
          rw [hR_ne, Polynomial.natDegree_zero] at hR_4
          omega
        have hf2_le1 : f2.totalDegree ≤ 1 := by
          by_contra hgt
          -- Verify directly that r0.natDegree ≤ 1 and r1.natDegree = 0 forces f2.totalDegree ≤ 1
          have hf2_eq : f2 = C (r0.coeff 0) + C (r0.coeff 1) * X 0 + C (r1.coeff 0) * X 1 := by
            apply MvPolynomial.funext; intro z
            have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
            rw [hz, hf2_eval, Polynomial.eq_C_of_natDegree_eq_zero hr1_deg0, Polynomial.eval_C,
                Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
            simp [Finset.sum_range_succ]; ring
          rw [hf2_eq] at hgt
          exact hgt (by
            refine le_trans (totalDegree_add _ _) (max_le (le_trans (totalDegree_add _ _) (max_le ?_ ?_)) ?_)
            · simp [totalDegree_C]
            · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])
            · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X]))
        have h2f := hlin' f2 hf2G hf2_ne
        omega
      · -- r1.natDegree = 1: linear factor divides r0^2 => r1 ∣ r0 => f2 = r1(X) * (Y + q0(X))!
        have hr1_1 : r1.natDegree = 1 := by omega
        have hr1_dvd_r0sq : r1 ∣ r0 ^ 2 := by
          have h0 : r0 ^ 2 = r1 * (r0 * b1 - r1 * b0) := by
            linear_combination hR_ne
          exact ⟨r0 * b1 - r1 * b0, h0⟩
        have hr1_prime : Prime r1 := by
          refine (Polynomial.irreducible_of_degree_eq_one (by
            rw [Polynomial.degree_eq_natDegree hr1_ne, hr1_1]; rfl)).prime
        have hr1_dvd_r0 : r1 ∣ r0 := hr1_prime.dvd_of_dvd_pow hr1_dvd_r0sq
        rcases hr1_dvd_r0 with ⟨q0, hq0⟩
        have hq0_deg : q0.natDegree ≤ 1 := by
          have hq0_ne : q0 = 0 ∨ q0 ≠ 0 := em _
          rcases hq0_ne with rfl | hne
          · simp
          · have := Polynomial.natDegree_mul hr1_ne hne
            rw [← hq0, hr1_1] at this; omega
        -- Every z ∈ Z' lies on L1 = {r1(z 0) = 0} or L2 = {z 1 + q0(z 0) = 0}!
        let L1 : Set (Fin 2 → ℂ) := {z | r1.coeff 0 + r1.coeff 1 * z 0 + 0 * z 1 = 0}
        let L2 : Set (Fin 2 → ℂ) := {z | q0.coeff 0 + q0.coeff 1 * z 0 + 1 * z 1 = 0}
        have hsub : Z' ⊆ (Z' ∩ L1) ∪ (Z' ∩ L2) := by
          intro z hz
          have hz_eq : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
          have h2 : eval ![z 0, z 1] f2 = 0 := by rw [← hz_eq]; exact (hZ'_eq ▸ hz) f2 hf2G
          rw [hf2_eval, hq0, Polynomial.eval_mul] at h2
          have hfac : r1.eval (z 0) * (z 1 + q0.eval (z 0)) = 0 := by linear_combination h2
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; refine ⟨hz, ?_⟩
            change r1.coeff 0 + r1.coeff 1 * z 0 + 0 * z 1 = 0
            rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)] at h1
            simp [Finset.sum_range_succ] at h1; linear_combination h1
          · right; refine ⟨hz, ?_⟩
            change q0.coeff 0 + q0.coeff 1 * z 0 + 1 * z 1 = 0
            rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)] at h2
            simp [Finset.sum_range_succ] at h2; linear_combination h2
        have hr1_c1 : r1.coeff 1 ≠ 0 := by
          rw [← hr1_1]; exact Polynomial.leadingCoeff_ne_zero.mpr hr1_ne
        have hL1 : (Z' ∩ L1).ncard ≤ 2 :=
          card_inter_linear_eq_zero_le hdeg' hZ'_eq hZ'_fin (Or.inl hr1_c1)
        have hL2 : (Z' ∩ L2).ncard ≤ 2 :=
          card_inter_linear_eq_zero_le hdeg' hZ'_eq hZ'_fin (Or.inr one_ne_zero)
        calc Z.ncard = Z'.ncard := hZ'_card.symm
          _ ≤ ((Z' ∩ L1) ∪ (Z' ∩ L2)).ncard :=
              Set.ncard_le_ncard hsub ((hZ'_fin.inter_of_left _).union (hZ'_fin.inter_of_left _))
          _ ≤ (Z' ∩ L1).ncard + (Z' ∩ L2).ncard := Set.ncard_union_le _ _
          _ ≤ 2 + 2 := add_le_add hL1 hL2
          _ = 4 := by norm_num

/-! ## Parts 1–3: Evaluation spaces, Lagrange interpolation, affine reduction -/

private lemma finset_card_le_of_eq_E1_E2 {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℂ} (hli : LinearIndependent ℂ F)
    (hdeg : ∀ i, (F i).totalDegree ≤ 2)
    {Z : Set (Fin n → ℂ)} (hZ_eq : Z = {x | ∀ i, eval x (F i) = 0}) (hZ_fin : Z.Finite)
    (heq : (degLE n 1).map ((LinearMap.pi fun z : Z => (aeval z.val).toLinearMap)) =
           (degLE n 2).map ((LinearMap.pi fun z : Z => (aeval z.val).toLinearMap))) :
    Z.ncard ≤ (n + 2).choose 2 - m := by
  letI : Fintype Z := hZ_fin.fintype
  let ev : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (Z → ℂ) :=
    LinearMap.pi fun z : Z => (aeval z.val).toLinearMap
  have hmul : ∀ p ∈ degLE n 1, ∀ q ∈ degLE n 1, ev (p * q) ∈ (degLE n 1).map ev := by
    intro p hp q hq
    rw [heq]
    have hdeg2 : (p * q).totalDegree ≤ 2 := by
      have := totalDegree_mul p q
      have hp' : p.totalDegree ≤ 1 := hp
      have hq' : q.totalDegree ≤ 1 := hq
      omega
    exact ⟨p * q, hdeg2, rfl⟩
  have hclosed : ∀ p : MvPolynomial (Fin n) ℂ, ev p ∈ (degLE n 1).map ev := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨C c, by simp [degLE, totalDegree_C], rfl⟩
    | add p q hp hq =>
      change ev (p + q) ∈ _; rw [map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      change ev (p * X i) ∈ _
      rcases hp with ⟨p1, hp1, hevp⟩
      have hmul_eq : ev (p * X i) = ev (p1 * X i) := by
        ext z; have := congr_fun hevp z
        simp only [ev, LinearMap.pi_apply, AlgHom.toLinearMap_apply, map_mul] at this ⊢
        rw [this]
      rw [hmul_eq]
      exact hmul p1 hp1 (X i) (by simp [degLE, totalDegree_X])
  -- Lagrange interpolation shows E1 = ⊤
  have hE1_top : (degLE n 1).map ev = ⊤ := by
    rw [eq_top_iff]; intro f _
    let ind : Z → MvPolynomial (Fin n) ℂ := fun z =>
      ∏ w ∈ univ.erase z,
        if hzw : z = w then 1
        else
          let i := (show ∃ i, z.val i ≠ w.val i from by
            by_contra hall; push Not at hall
            exact hzw (Subtype.ext (funext hall))).choose
          C (z.val i - w.val i)⁻¹ * (X i - C (w.val i))
    have hsum : ev (∑ z : Z, C (f z) * ind z) = f := by
      ext w
      simp only [ev, LinearMap.pi_apply, AlgHom.toLinearMap_apply, map_sum, map_mul, eval_C]
      rw [sum_eq_single w]
      · simp only [ind, map_prod]
        have hprod1 : ∏ u ∈ univ.erase w,
            aeval w.val (if hwu : w = u then 1 else
              let i := (show ∃ i, w.val i ≠ u.val i from by
                by_contra hall; push Not at hall
                exact hwu (Subtype.ext (funext hall))).choose
              C (w.val i - u.val i)⁻¹ * (X i - C (u.val i))) = 1 := by
          refine prod_eq_one fun u hu => ?_
          have hwu : w ≠ u := (ne_of_mem_erase hu).symm
          rw [dif_neg hwu]
          have hne := (show ∃ i, w.val i ≠ u.val i from by
            by_contra hall; push Not at hall
            exact hwu (Subtype.ext (funext hall))).choose_spec
          simp only [map_mul, aeval_C, map_sub, aeval_X, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
        rw [hprod1, mul_one]
        simp
      · intro z _ hzw
        have h0 : aeval w.val (ind z) = 0 := by
          dsimp [ind]; rw [map_prod]
          refine prod_eq_zero (mem_erase.mpr ⟨hzw.symm, mem_univ w⟩) ?_
          rw [dif_neg hzw]
          simp
        rw [h0, mul_zero]
      · intro h; exact absurd (mem_univ w) h
    rw [← hsum]
    exact hclosed _
  -- Rank-nullity on ev restricted to degLE n 2
  let ev2 : degLE n 2 →ₗ[ℂ] (Z → ℂ) := ev.comp (degLE n 2).subtype
  have hrange : LinearMap.range ev2 = (degLE n 2).map ev := by
    ext f; simp [ev2, Submodule.mem_map]
  have hrank := LinearMap.finrank_range_add_finrank_ker ev2
  rw [hrange, ← heq, hE1_top, finrank_top, Module.finrank_pi, finrank_degLE_two] at hrank
  have hW_le : m ≤ Module.finrank ℂ (LinearMap.ker ev2) := by
    let F2 : Fin m → degLE n 2 := fun i => ⟨F i, hdeg i⟩
    have hli2 : LinearIndependent ℂ F2 := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hval : ∑ i, c i • F i = 0 := by simpa [F2] using congr_arg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hli c hval
    let W : Submodule ℂ (degLE n 2) := Submodule.span ℂ (Set.range F2)
    have hW_ker : W ≤ LinearMap.ker ev2 := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      ext z; change eval z.val (F i) = 0
      have hz := z.property
      have hz' : z.val ∈ {x | ∀ j, eval x (F j) = 0} := by rwa [← hZ_eq]
      exact hz' i
    calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ = Module.finrank ℂ W := (finrank_span_eq_card hli2).symm
      _ ≤ Module.finrank ℂ (LinearMap.ker ev2) := Submodule.finrank_mono hW_ker
  rw [Set.ncard_eq_toFinset_card Z hZ_fin]
  have hcard : hZ_fin.toFinset.card = Fintype.card Z := hZ_fin.card_toFinset
  have hfin_Z : Module.finrank ℂ (Z → ℂ) = Fintype.card Z := by
    rw [Module.finrank_pi]
  omega

private lemma eval_affine_aeval {n d : ℕ} (z0 : Fin n → ℂ) (w : Fin d → Fin n → ℂ)
    (p : MvPolynomial (Fin n) ℂ) (t : Fin d → ℂ) :
    eval t (aeval (fun i => C (z0 i) + ∑ j : Fin d, C (w j i) * X j) p) =
      eval (z0 + ∑ j : Fin d, t j • w j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_add, map_sum, eval_C,
        map_mul (eval (z0 + ∑ j : Fin d, t j • w j)) p (X i),
        eval_X (f := z0 + ∑ j : Fin d, t j • w j), Pi.add_apply, Finset.sum_apply]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]

end OMA.P_mo_454742_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_454742_c2.main := by
  intro n m hnm F hli hdeg Z hZ_eq hZ_fin
  open OMA.S_mo_454742_c2 OMA.P_mo_454742_c2 MvPolynomial Finset Submodule in
  have hdeg_le : ∀ i, (F i).totalDegree ≤ 2 := fun i => le_of_eq (hdeg i)
  suffices hmain : Z.ncard ≤ if (n + 2).choose 2 - m ≤ 4 then (n + 2).choose 2 - m
      else bound (min n ((n + 2).choose 2 - m - 2)) by omega
  set r := (n + 2).choose 2 - m
  have hm_le : m ≤ (n + 2).choose 2 := by
    haveI : Module.Finite ℂ (degLE n 2) := by
      let S := deg2Finset n
      let e' : degLE n 2 ≃ₗ[ℂ] (S → ℂ) :=
        { toFun := fun p s => p.val.coeff s.val
          invFun := fun f => ⟨∑ s : S, monomial s.val (f s), by
            change (∑ s : S, monomial s.val (f s)).totalDegree ≤ 2
            refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun s _ => ?_)
            exact le_trans (totalDegree_monomial_le _ _) ((mem_deg2Finset_iff s.val).mp s.property)⟩
          left_inv := fun p => by
            apply Subtype.ext; ext d; simp only [coeff_sum, coeff_monomial]
            by_cases hd : d ∈ S
            · rw [sum_eq_single ⟨d, hd⟩ (fun s _ hs => if_neg (fun h => hs (Subtype.ext h)))
                  (fun h => absurd (mem_univ _) h), if_pos rfl]
            · rw [sum_eq_zero fun s _ => if_neg (fun h => hd (by rw [← h]; exact s.property))]
              symm; by_contra hne
              exact hd ((mem_deg2Finset_iff d).mpr
                (le_trans (le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e))
                  (mem_support_iff.mpr hne)) p.property))
          right_inv := fun f => by
            ext s; simp only [coeff_sum, coeff_monomial]
            rw [sum_eq_single s (fun t _ ht => if_neg (fun h => ht (Subtype.ext h)))
                (fun h => absurd (mem_univ _) h), if_pos rfl]
          map_add' := fun p q => by ext s; simp [coeff_add]
          map_smul' := fun c p => by ext s; simp [coeff_smul] }
      exact Module.Finite.equiv e'.symm
    let F2 : Fin m → degLE n 2 := fun i => ⟨F i, hdeg_le i⟩
    have hli2 : LinearIndependent ℂ F2 := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hval : ∑ i, c i • F i = 0 := by simpa [F2] using congr_arg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hli c hval
    have hdim_sub : Module.finrank ℂ (degLE n 2) = (n + 2).choose 2 := finrank_degLE_two n
    have hcard_le : m ≤ Module.finrank ℂ (degLE n 2) := by simpa using hli2.fintype_card_le_finrank
    omega
  by_cases hZe : Z = ∅
  · rw [hZe, Set.ncard_empty]; exact Nat.zero_le _
  rcases Set.nonempty_iff_ne_empty.mpr hZe with ⟨z0, hz0⟩
  letI : Fintype Z := hZ_fin.fintype
  let ev : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (Z → ℂ) :=
    LinearMap.pi fun z : Z => (aeval z.val).toLinearMap
  let E1 : Submodule ℂ (Z → ℂ) := (degLE n 1).map ev
  let E2 : Submodule ℂ (Z → ℂ) := (degLE n 2).map ev
  have hE1_le_E2 : E1 ≤ E2 := Submodule.map_mono (fun p hp => le_trans hp (by decide : 1 ≤ 2))
  have hE2_le_r : Module.finrank ℂ E2 ≤ r := by
    let ev2 : degLE n 2 →ₗ[ℂ] (Z → ℂ) := ev.comp (degLE n 2).subtype
    have hrange : LinearMap.range ev2 = E2 := by ext f; simp [ev2, E2, Submodule.mem_map]
    have hrank := LinearMap.finrank_range_add_finrank_ker ev2
    rw [hrange, finrank_degLE_two] at hrank
    have hW_le : m ≤ Module.finrank ℂ (LinearMap.ker ev2) := by
      let F2 : Fin m → degLE n 2 := fun i => ⟨F i, hdeg_le i⟩
      have hli2 : LinearIndependent ℂ F2 := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hval : ∑ i, c i • F i = 0 := by simpa [F2] using congr_arg Subtype.val hc
        exact Fintype.linearIndependent_iff.mp hli c hval
      let W : Submodule ℂ (degLE n 2) := Submodule.span ℂ (Set.range F2)
      have hW_ker : W ≤ LinearMap.ker ev2 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        ext z; change eval z.val (F i) = 0
        have hz' : z.val ∈ {x | ∀ j, eval x (F j) = 0} := by
          have hz := z.property; rwa [← hZ_eq]
        exact hz' i
      calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
        _ = Module.finrank ℂ W := (finrank_span_eq_card hli2).symm
        _ ≤ Module.finrank ℂ (LinearMap.ker ev2) := Submodule.finrank_mono hW_ker
    omega
  by_cases hE_eq : E1 = E2
  · have hcard_le_r : Z.ncard ≤ r := finset_card_le_of_eq_E1_E2 hli hdeg_le hZ_eq hZ_fin hE_eq
    split_ifs with hr4
    · exact hcard_le_r
    · exact le_trans hcard_le_r (r_le_bound_min hnm (by omega))
  · -- Strict inclusion E1 < E2
    have hE1_lt_E2 : Module.finrank ℂ E1 < Module.finrank ℂ E2 :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hE1_le_E2 hE_eq)
    have h1_le_E1 : 1 ≤ Module.finrank ℂ E1 := by
      have hmem : (fun _ : Z => (1 : ℂ)) ∈ E1 := ⟨1, by simp [degLE], by ext z; simp [ev]⟩
      have hne : (fun _ : Z => (1 : ℂ)) ≠ 0 := fun h => by
        have := congr_fun h ⟨z0, hz0⟩; simp at this
      calc 1 = Module.finrank ℂ (Submodule.span ℂ {(fun _ : Z => (1 : ℂ))}) :=
            (finrank_span_singleton hne).symm
        _ ≤ Module.finrank ℂ E1 := Submodule.finrank_mono (Submodule.span_le.mpr (by simpa using hmem))
    set d := Module.finrank ℂ E1 - 1
    have hd_le_r : d ≤ r - 2 := by omega
    -- Affine span U = span {z - z0 | z ∈ Z} has finrank U = d ≤ n
    let U : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {w | ∃ z ∈ Z, w = z - z0}
    let φ : (Fin n → ℂ) →ₗ[ℂ] (Z → ℂ) :=
      { toFun := fun a z => ∑ i : Fin n, a i * (z.val i - z0 i)
        map_add' := fun a b => by ext z; simp [add_mul, sum_add_distrib]
        map_smul' := fun c a => by ext z; simp [mul_assoc, Finset.mul_sum] }
    have hE1_split : E1 = Submodule.span ℂ {(fun _ : Z => (1 : ℂ))} ⊔ LinearMap.range φ := by
      apply le_antisymm
      · rintro _ ⟨p, hp, rfl⟩
        -- Any linear poly p ∈ degLE n 1 splits into p(z0) + ∑ a_i (z_i - z0_i)
        let a : Fin n → ℂ := fun i => p.coeff (Finsupp.single i 1)
        have hlin_eq : ∀ z : Fin n → ℂ, eval z p = eval z0 p + ∑ i : Fin n, a i * (z i - z0 i) := by
          intro z
          have hp_eq : p = C (p.coeff 0) + ∑ i : Fin n, C (a i) * X i := by
            ext e
            simp only [coeff_add, coeff_C, coeff_sum, coeff_C_mul, coeff_X']
            by_cases he0 : e = 0
            · subst he0; simp [show ∀ i : Fin n, Finsupp.single i (1 : ℕ) ≠ 0 by
                intro i h; have := congr_arg (fun f : Fin n →₀ ℕ => f i) h; simp at this]
            · rw [if_neg (Ne.symm he0), zero_add]
              by_cases hex : ∃ i : Fin n, e = Finsupp.single i 1
              · rcases hex with ⟨i, rfl⟩
                rw [sum_eq_single i (fun j _ hj => by
                    rw [if_neg (by intro h; have := congr_arg (fun f : Fin n →₀ ℕ => f j) h; simp [hj] at this),
                        mul_zero])
                    (fun h => absurd (mem_univ _) h), if_pos rfl, mul_one]
              · push Not at hex
                rw [sum_eq_zero fun j _ => by rw [if_neg (Ne.symm (hex j)), mul_zero]]
                by_contra hne
                have hle := le_trans (le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ v => v))
                  (mem_support_iff.mpr hne)) hp
                have hcard1 : e.support.card = 1 := by
                  have hsc : e.support.card ≤ e.sum (fun _ v => v) := by
                    rw [Finsupp.sum]; calc e.support.card = ∑ _i ∈ e.support, 1 := by simp
                      _ ≤ ∑ i ∈ e.support, e i := sum_le_sum fun i hi =>
                          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
                  have hpos : 0 < e.support.card :=
                    card_pos.mpr (Finsupp.support_nonempty_iff.mpr he0)
                  omega
                rcases card_eq_one.mp hcard1 with ⟨i, hi⟩
                have hei : e i = 1 := by
                  rw [Finsupp.sum, hi, sum_singleton] at hle
                  have hpos : 0 < e i := Nat.pos_of_ne_zero
                    (Finsupp.mem_support_iff.mp (by rw [hi]; exact mem_singleton_self i))
                  omega
                exact hex i (by
                  ext j; by_cases hji : j = i
                  · subst hji; simp [hei]
                  · have : j ∉ e.support := by rw [hi]; simp [hji]
                    simp [Finsupp.notMem_support_iff.mp this, hji])
          rw [hp_eq]; simp [mul_sub, sum_sub_distrib]
        have heq_f : ev p = (eval z0 p) • (fun _ : Z => (1 : ℂ)) + φ a := by
          ext z; simpa [ev, φ] using hlin_eq z.val
        rw [heq_f]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          (Submodule.mem_sup_right ⟨a, rfl⟩)
      · refine sup_le ?_ ?_
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          exact ⟨1, by simp [degLE], by ext z; simp [ev]⟩
        · rintro _ ⟨a, rfl⟩
          refine ⟨∑ i : Fin n, C (a i) * (X i - C (z0 i)), ?_, ?_⟩
          · refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun i _ => ?_)
            refine le_trans (totalDegree_mul _ _) ?_
            rw [totalDegree_C, zero_add]
            exact le_trans (totalDegree_sub _ _) (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          · ext z; simp [ev, φ]
    have hdisj : Submodule.span ℂ {(fun _ : Z => (1 : ℂ))} ⊓ LinearMap.range φ = ⊥ := by
      rw [eq_bot_iff]; rintro f ⟨h1, a, ha⟩
      change f ∈ Submodule.span ℂ {(fun _ : Z => (1 : ℂ))} at h1
      rw [Submodule.mem_span_singleton] at h1
      rcases h1 with ⟨c, rfl⟩
      have h0 := congr_fun ha ⟨z0, hz0⟩
      simp [φ] at h0; simp [h0.symm]
    have hrange_φ_dim : Module.finrank ℂ (LinearMap.range φ) = d := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℂ {(fun _ : Z => (1 : ℂ))}) (LinearMap.range φ)
      rw [← hE1_split, hdisj, finrank_bot, add_zero, finrank_span_singleton (fun h => by
        have := congr_fun h ⟨z0, hz0⟩; simp at this)] at hsum
      omega
    have hU_dim : Module.finrank ℂ U = d := by
      -- ker φ = annihilator of U, so finrank U = n - finrank (ker φ) = finrank (range φ) = d
      let pair : U →ₗ[ℂ] (Module.Dual ℂ (Fin n → ℂ)) :=
        { toFun := fun u => { toFun := fun a => ∑ i : Fin n, a i * u.val i
                              map_add' := fun a b => by simp [add_mul, sum_add_distrib]
                              map_smul' := fun c a => by simp [mul_assoc, Finset.mul_sum] }
          map_add' := fun u v => by ext a; simp [mul_add, sum_add_distrib]
          map_smul' := fun c u => by ext a; simp [mul_left_comm, Finset.mul_sum] }
      let ψ : (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ U :=
        { toFun := fun a => { toFun := fun u => ∑ i : Fin n, a i * u.val i
                              map_add' := fun u v => by simp [mul_add, sum_add_distrib]
                              map_smul' := fun c u => by simp [mul_left_comm, Finset.mul_sum] }
          map_add' := fun a b => by ext u; simp [add_mul, sum_add_distrib]
          map_smul' := fun c a => by ext u; simp [mul_assoc, Finset.mul_sum] }
      have hker_eq : LinearMap.ker φ = LinearMap.ker ψ := by
        ext a; simp only [LinearMap.mem_ker]; constructor
        · intro ha; ext u
          change ∑ i : Fin n, a i * u.val i = 0
          have hu : u.val ∈ U := u.property
          refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
            simp [mul_add, sum_add_distrib, hx, hy]) (fun c x _ hx => by
            simp [mul_left_comm, ← Finset.mul_sum, hx]) hu
          rintro _ ⟨z, hz, rfl⟩
          exact congr_fun ha ⟨z, hz⟩
        · intro ha; ext z
          have hzU : z.val - z0 ∈ U := Submodule.subset_span ⟨z.val, z.property, rfl⟩
          have := congr_arg (fun f => f ⟨z.val - z0, hzU⟩) ha
          simpa [φ, ψ] using this
      have hψ_surj : Function.Surjective ψ := by
        intro f
        let bU := Module.finBasis ℂ U
        have hcomp : Function.Surjective (fun a : Fin n → ℂ => fun j : Fin (Module.finrank ℂ U) =>
            ∑ i : Fin n, a i * (bU j).val i) := by
          let L : (Fin n → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
            { toFun := fun a j => ∑ i : Fin n, a i * (bU j).val i
              map_add' := fun a b => by ext j; simp [add_mul, sum_add_distrib]
              map_smul' := fun c a => by ext j; simp [mul_assoc, Finset.mul_sum] }
          -- L is surjective because its transpose (c ↦ ∑ j, c j • bU j) is injective!
          have hT_inj : Function.Injective (fun c : Fin (Module.finrank ℂ U) → ℂ =>
              ∑ j, c j • (bU j).val) := by
            intro c1 c2 h
            have hsub : ∑ j, (c1 j - c2 j) • bU j = 0 := by
              apply Subtype.ext; simp [sub_smul, sub_eq_zero.mpr h]
            ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsub j)
          rw [show (fun a j => ∑ i : Fin n, a i * (bU j).val i) = L from rfl]
          -- By dimension: finrank (range L) = finrank (Fin dim → ℂ)
          have hrank_eq : Module.finrank ℂ (LinearMap.range L) = Module.finrank ℂ U := by
            by_contra hne
            have hlt : Module.finrank ℂ (LinearMap.range L) < Module.finrank ℂ (Fin (Module.finrank ℂ U) → ℂ) := by
              rw [Module.finrank_pi_fintype]; simp [Module.finrank_self]
              exact lt_of_le_of_ne (by simpa [Module.finrank_pi_fintype] using Submodule.finrank_le (LinearMap.range L)) hne
            have hne_top : LinearMap.range L ≠ ⊤ := fun ht => by
              rw [ht, finrank_top] at hlt; exact lt_irrefl _ hlt
            rcases Submodule.exists_isCompl (LinearMap.range L) with ⟨K, hK⟩
            have hKpos : 0 < Module.finrank ℂ K := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) K
              rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
              omega
            let bK := Module.finBasis ℂ K
            have hne0 : (bK ⟨0, hKpos⟩).val ≠ 0 := fun h => bK.ne_zero ⟨0, hKpos⟩ (Subtype.ext h)
            -- Pick a nonzero functional vanishing on range L
            let pr : (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] K :=
              Submodule.linearProjOfIsCompl K (LinearMap.range L) hK.symm
            let α : (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] ℂ :=
              (bK.coord ⟨0, hKpos⟩).comp pr
            let c : Fin (Module.finrank ℂ U) → ℂ := fun j => α (Pi.single j 1)
            have hc_ne : c ≠ 0 := fun hc0 => by
              have hα0 : α = 0 := by
                apply LinearMap.ext; intro x
                have hx : x = ∑ j, x j • Pi.single j 1 := by ext k; simp [Pi.single_apply]
                rw [hx, map_sum]
                exact sum_eq_zero fun j _ => by
                  rw [map_smul, show α (Pi.single j 1) = 0 from congr_fun hc0 j, smul_zero]
              have := congr_arg (fun g => g (bK ⟨0, hKpos⟩).val) hα0
              change bK.coord ⟨0, hKpos⟩ (pr (bK ⟨0, hKpos⟩).val) = 0 at this
              rw [show pr (bK ⟨0, hKpos⟩).val = bK ⟨0, hKpos⟩ from
                Submodule.linearProjOfIsCompl_apply_left hK.symm (bK ⟨0, hKpos⟩)] at this
              simp at this
            have hvan : ∀ i : Fin n, (∑ j, c j • (bU j).val) i = 0 := fun i => by
              have h0 : α (L (Pi.single i 1)) = 0 := by
                change bK.coord ⟨0, hKpos⟩ (pr (L (Pi.single i 1))) = 0
                have hmem : L (Pi.single i 1) ∈ LinearMap.range L := ⟨Pi.single i 1, rfl⟩
                rw [show pr (L (Pi.single i 1)) = 0 from
                  Submodule.linearProjOfIsCompl_apply_right hK.symm ⟨L (Pi.single i 1), hmem⟩,
                  map_zero]
              have hL_eq : L (Pi.single i 1) = ∑ j, ((bU j).val i) • Pi.single j 1 := by
                ext j; simp [L, Pi.single_apply]
              rw [hL_eq, map_sum] at h0
              simpa [c, mul_comm] using h0
            exact hc_ne (hT_inj (by
              change ∑ j, c j • (bU j).val = ∑ j, (0 : ℂ) • (bU j).val
              simp only [zero_smul, sum_const_zero]
              ext i
              have hi := hvan i
              rw [Finset.sum_apply] at hi
              simpa using hi))
          exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
            rw [hrank_eq, Module.finrank_pi_fintype]; simp [Module.finrank_self]))
        rcases hcomp (fun j => f (bU j)) with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        apply bU.ext; intro j; exact congr_fun ha j
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hrange_φ_dim] at h1
      rw [← hker_eq, LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq] at h2
      omega
    have hd_le_n : d ≤ n := by
      rw [← hU_dim]
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
    -- Pull back F along affine parametrization ι : (Fin d → ℂ) → (Fin n → ℂ)
    let bU := Module.finBasisOfFinrankEq ℂ U hU_dim
    let ι : (Fin d → ℂ) → (Fin n → ℂ) := fun t => z0 + ∑ j : Fin d, t j • (bU j).val
    have hι_inj : Function.Injective ι := by
      intro t1 t2 h
      have hsub : ∑ j : Fin d, (t1 j - t2 j) • bU j = 0 := by
        apply Subtype.ext
        have : ∑ j : Fin d, t1 j • (bU j).val = ∑ j : Fin d, t2 j • (bU j).val :=
          add_left_cancel h
        simp [sub_smul, sub_eq_zero.mpr this]
      ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsub j)
    let pb : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
      aeval fun i => C (z0 i) + ∑ j : Fin d, C ((bU j).val i) * X j
    have hpb_eval : ∀ p t, eval t (pb p) = eval (ι t) p :=
      fun p t => eval_affine_aeval z0 (fun j => (bU j).val) p t
    have hpb_deg : ∀ p, (pb p).totalDegree ≤ p.totalDegree := fun p => by
      change (eval₂ (algebraMap ℂ (MvPolynomial (Fin d) ℂ))
        (fun i => C (z0 i) + ∑ j : Fin d, C ((bU j).val i) * X j) p).totalDegree ≤ p.totalDegree
      rw [eval₂_eq']
      refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun e he => ?_)
      refine le_trans (totalDegree_mul _ _) ?_
      rw [show (algebraMap ℂ (MvPolynomial (Fin d) ℂ) (coeff e p)) = C (coeff e p) from rfl,
          totalDegree_C, zero_add]
      refine le_trans (totalDegree_finset_prod _ _) ?_
      have hlin : ∀ i : Fin n, (C (z0 i) + ∑ j : Fin d, C ((bU j).val i) * X j).totalDegree ≤ 1 := fun i => by
        refine le_trans (totalDegree_add _ _) (max_le (by simp [totalDegree_C]) ?_)
        refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun j _ => ?_)
        exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])
      refine le_trans (sum_le_sum fun i _ =>
        le_trans (totalDegree_pow _ _) (by
          calc e i * (C (z0 i) + ∑ j : Fin d, C ((bU j).val i) * X j).totalDegree
              ≤ e i * 1 := Nat.mul_le_mul_left _ (hlin i)
            _ = e i := mul_one _)) ?_
      calc ∑ i : Fin n, e i = e.sum (fun _ v => v) :=
            (Finsupp.sum_fintype e (fun _ v => v) (by simp)).symm
        _ ≤ p.totalDegree := le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ v => v)) he
    let G : Fin m → MvPolynomial (Fin d) ℂ := fun i => pb (F i)
    let Z0 : Set (Fin d → ℂ) := {t | ∀ i, eval t (G i) = 0}
    have hZ0_eq : ι '' Z0 = Z := by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩; rw [hZ_eq]; intro i; rw [← hpb_eval]; exact ht i
      · intro hz
        have hzU : z - z0 ∈ U := Submodule.subset_span ⟨z, hz, rfl⟩
        let t : Fin d → ℂ := fun j => bU.repr ⟨z - z0, hzU⟩ j
        have hιt : ι t = z := by
          dsimp [ι, t]
          have : ∑ j : Fin d, bU.repr ⟨z - z0, hzU⟩ j • (bU j).val = z - z0 := by
            have hs := congr_arg Subtype.val (bU.sum_repr ⟨z - z0, hzU⟩)
            rwa [AddSubmonoidClass.coe_finset_sum] at hs
          rw [this, add_sub_cancel]
        refine ⟨t, fun i => by rw [hpb_eval, hιt]; exact (hZ_eq ▸ hz) i, hιt⟩
    have hZ0_fin : Z0.Finite := hZ_fin.preimage (by
      intro t1 _ t2 _ h; exact hι_inj h) |>.subset (fun t ht => by
      change ι t ∈ Z; rw [← hZ0_eq]; exact ⟨t, ht, rfl⟩)
    have hZ0_card : Z0.ncard = Z.ncard := by
      rw [← hZ0_eq, Set.ncard_image_of_injective Z0 hι_inj]
    -- Apply bound by r
    split_ifs with hr4
    · -- r ≤ 4: since 1 ≤ finrank E1 < finrank E2 ≤ r, we have r ∈ {2, 3, 4} and d ≤ r - 2 ≤ 2
      have hr2 : 2 ≤ r := by omega
      have hG_deg : ∀ i, (G i).totalDegree ≤ 2 := fun i => le_trans (hpb_deg (F i)) (hdeg_le i)
      by_cases h2 : r = 2
      · have hd0 : d = 0 := by omega
        clear_value d; subst hd0
        have h1 := card_common_zeros_le 0 2 m G hG_deg Z0 rfl hZ0_fin
        simp only [↓reduceIte] at h1
        rw [← hZ0_card]; exact le_trans h1 (by omega)
      · by_cases h3 : r = 3
        · have hd1 : d ≤ 1 := by omega
          by_cases hd0 : d = 0
          · clear_value d; subst hd0
            have h1 := card_common_zeros_le 0 2 m G hG_deg Z0 rfl hZ0_fin
            simp only [↓reduceIte] at h1
            rw [← hZ0_card]; exact le_trans h1 (by omega)
          · have hd_eq : d = 1 := by omega
            clear_value d; subst hd_eq
            have h1 := card_common_zeros_le 1 2 m G hG_deg Z0 rfl hZ0_fin
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, pow_one] at h1
            rw [← hZ0_card]; exact le_trans h1 (by omega)
        · have hr_eq : r = 4 := by omega
          have hd2 : d ≤ 2 := by omega
          by_cases hd_lt : d ≤ 1
          · clear_value d
            interval_cases d
            · have h1 := card_common_zeros_le 0 2 m G hG_deg Z0 rfl hZ0_fin
              simp only [↓reduceIte] at h1
              rw [← hZ0_card]; exact le_trans h1 (by omega)
            · have h1 := card_common_zeros_le 1 2 m G hG_deg Z0 rfl hZ0_fin
              simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, pow_one] at h1
              rw [← hZ0_card]; exact le_trans h1 (by omega)
          · have hd_eq : d = 2 := by omega
            clear_value d; subst hd_eq
            -- Compute finrank (span G) ≥ (2+2).choose 2 - 4 = 2!
            let Gsub : Submodule ℂ (MvPolynomial (Fin 2) ℂ) := Submodule.span ℂ (Set.range G)
            have hGsub_dim : 2 ≤ Module.finrank ℂ Gsub := by
              -- Use rank-nullity on pb restricted to degLE n 2 → degLE 2 2: it is SURJECTIVE!
              let π2 : degLE n 2 →ₗ[ℂ] degLE 2 2 :=
                { toFun := fun p => ⟨pb p.val, le_trans (hpb_deg p.val) p.property⟩
                  map_add' := fun p q => by apply Subtype.ext; simp [map_add]
                  map_smul' := fun c p => by apply Subtype.ext; simp [map_smul] }
              have hπ2_surj : Function.Surjective π2 := by
                -- Build an affine left inverse `ρ : (Fin n → ℂ) → (Fin 2 → ℂ)` with `ρ (ι t) = t`!
                rcases Submodule.exists_isCompl U with ⟨V, hUV⟩
                let prU : (Fin n → ℂ) →ₗ[ℂ] U := Submodule.linearProjOfIsCompl U V hUV
                let sec : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
                  aeval fun j => ∑ i : Fin n, C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i))
                have hsec_deg : ∀ q : MvPolynomial (Fin 2) ℂ, (sec q).totalDegree ≤ q.totalDegree := fun q => by
                  change (eval₂ (algebraMap ℂ (MvPolynomial (Fin n) ℂ))
                    (fun j => ∑ i : Fin n, C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i))) q).totalDegree ≤ q.totalDegree
                  rw [eval₂_eq']
                  refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun e he => ?_)
                  refine le_trans (totalDegree_mul _ _) ?_
                  rw [show (algebraMap ℂ (MvPolynomial (Fin n) ℂ) (coeff e q)) = C (coeff e q) from rfl,
                      totalDegree_C, zero_add]
                  refine le_trans (totalDegree_finset_prod _ _) ?_
                  have hl : ∀ j : Fin 2, (∑ i : Fin n, C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i))).totalDegree ≤ 1 := fun j => by
                    refine le_trans (totalDegree_finset_sum _ _) (Finset.sup_le fun i _ => ?_)
                    exact le_trans (totalDegree_mul _ _) (by
                      rw [totalDegree_C, zero_add]
                      exact le_trans (totalDegree_sub _ _) (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C])))
                  refine le_trans (sum_le_sum fun j _ =>
                    le_trans (totalDegree_pow _ _) (by
                      calc e j * (∑ i : Fin n, C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i))).totalDegree
                          ≤ e j * 1 := Nat.mul_le_mul_left _ (hl j)
                        _ = e j := mul_one _)) ?_
                  calc ∑ j : Fin 2, e j = e.sum (fun _ v => v) :=
                        (Finsupp.sum_fintype e (fun _ v => v) (by simp)).symm
                    _ ≤ q.totalDegree := le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ v => v)) he
                have hpb_sec : ∀ q : MvPolynomial (Fin 2) ℂ, pb (sec q) = q := fun q => by
                  apply MvPolynomial.funext; intro t
                  rw [hpb_eval]
                  dsimp [sec]; induction q using MvPolynomial.induction_on with
                  | C c => simp
                  | add p1 p2 h1 h2 => simp [map_add, h1, h2]
                  | mul_X p1 j h1 =>
                    rw [map_mul, map_mul, h1]
                    congr 1
                    rw [show (bind₁ fun j => ∑ i : Fin n, C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i))) (X j) =
                      ∑ i : Fin n, C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i)) from bind₁_X_right _ j,
                      map_sum, map_mul (eval t) p1 (X j), eval_X]
                    have hrepr : ∑ i : Fin n, eval (ι t) (C (bU.repr (prU (Pi.single i 1)) j) * (X i - C (z0 i))) =
                        bU.repr (prU (ι t - z0)) j := by
                      have hpt : ι t - z0 = ∑ i : Fin n, (ι t i - z0 i) • Pi.single i 1 := by
                        ext l; simp [Pi.single_apply]
                      conv_rhs => rw [hpt, map_sum, map_sum]
                      simp [map_smul, mul_comm]
                    rw [hrepr]
                    have hmem : ι t - z0 = (∑ k : Fin 2, t k • bU k).val := by simp [ι]
                    have hpr_eq : prU (ι t - z0) = ∑ k : Fin 2, t k • bU k := by
                      rw [hmem]; exact Submodule.linearProjOfIsCompl_apply_left hUV _
                    rw [hpr_eq, map_sum]; simp [map_smul]; left; fin_cases j <;> simp
                intro q; exact ⟨⟨sec q.val, le_trans (hsec_deg q.val) q.property⟩, Subtype.ext (hpb_sec q.val)⟩
              -- W = span F ≤ degLE n 2; ev2 factors through π2!
              let F2 : Fin m → degLE n 2 := fun i => ⟨F i, hdeg_le i⟩
              have hli2 : LinearIndependent ℂ F2 := by
                rw [Fintype.linearIndependent_iff]; intro c hc
                have hval : ∑ i, c i • F i = 0 := by simpa [F2] using congr_arg Subtype.val hc
                exact Fintype.linearIndependent_iff.mp hli c hval
              let W : Submodule ℂ (degLE n 2) := Submodule.span ℂ (Set.range F2)
              have hdimW : Module.finrank ℂ W = m := by
                rw [finrank_span_eq_card hli2, Fintype.card_fin]
              let Gsub2 : Submodule ℂ (degLE 2 2) := W.map π2
              have hGsub_eq : Gsub2.map (degLE 2 2).subtype = Gsub := by
                dsimp only [Gsub2, W, Gsub]
                rw [← Submodule.map_comp, Submodule.map_span]
                congr 1; ext p; simp only [Set.mem_image, Set.mem_range, LinearMap.comp_apply,
                  Submodule.coe_subtype, π2, F2, G]
                exact ⟨fun ⟨_, ⟨i, rfl⟩, hp⟩ => ⟨i, hp⟩, fun ⟨i, hp⟩ => ⟨F2 i, ⟨i, rfl⟩, hp⟩⟩
              have hdimGsub : Module.finrank ℂ Gsub2 = Module.finrank ℂ Gsub := by
                rw [← hGsub_eq, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Gsub2)]
              have hker_le_W : LinearMap.ker π2 ≤ W ∨ ¬ (LinearMap.ker π2 ≤ W) := em _
              have hcodim : Module.finrank ℂ (degLE 2 2) - Module.finrank ℂ Gsub2 ≤ r := by
                -- Actually we need `finrank (degLE 2 2) - finrank (W.map π2) ≤ finrank (degLE n 2) - finrank W`!
                -- Since π2 is surjective, `degLE 2 2 ⧸ Gsub2` is a quotient of `degLE n 2 ⧸ W`!
                let qmap : (degLE n 2 ⧸ W) →ₗ[ℂ] (degLE 2 2 ⧸ Gsub2) :=
                  Submodule.mapQ W Gsub2 π2 (fun x hx => ⟨x, hx, rfl⟩)
                have hqsurj : Function.Surjective qmap := by
                  intro y; rcases Submodule.Quotient.mk_surjective Gsub2 y with ⟨q, rfl⟩
                  rcases hπ2_surj q with ⟨p, rfl⟩
                  exact ⟨Submodule.Quotient.mk p, rfl⟩
                have hle_quot : Module.finrank ℂ (degLE 2 2 ⧸ Gsub2) ≤ Module.finrank ℂ (degLE n 2 ⧸ W) :=
                  LinearMap.finrank_le_finrank_of_surjective hqsurj
                have hq1 := Submodule.finrank_quotient_add_finrank W
                have hq2 := Submodule.finrank_quotient_add_finrank Gsub2
                rw [finrank_degLE_two, hdimW] at hq1
                rw [finrank_degLE_two] at hq2 ⊢
                omega
              rw [← hdimGsub]
              have := finrank_degLE_two 2
              simp [Nat.choose] at this
              omega
            have hZ0_eq' : Z0 = {t | ∀ g ∈ Gsub, eval t g = 0} := by
              ext t; constructor
              · intro ht g hg
                refine Submodule.span_induction ?_ (by simp)
                  (fun x y _ _ hx hy => by simp [map_add, hx, hy])
                  (fun c x _ hx => by simp [hx]) hg
                rintro _ ⟨i, rfl⟩; exact ht i
              · intro ht i; exact ht (G i) (Submodule.subset_span ⟨i, rfl⟩)
            have hGsub_deg : ∀ g ∈ Gsub, g.totalDegree ≤ 2 := by
              intro g hg
              refine Submodule.span_induction ?_ (by simp)
                (fun x y _ _ hx hy => le_trans (totalDegree_add _ _) (max_le hx hy))
                (fun c x _ hx => le_trans (totalDegree_smul_le c x) hx) hg
              rintro _ ⟨i, rfl⟩; exact hG_deg i
            haveI : Module.Finite ℂ Gsub := Module.Finite.span_of_finite ℂ (Set.finite_range G)
            rw [← hZ0_card, hr_eq]
            exact card_two_quadrics_le_four hGsub_deg hGsub_dim hZ0_eq' hZ0_fin
    · -- r ≥ 5: general Newton-basis elimination bound
      have hG_deg : ∀ i, (G i).totalDegree ≤ 2 := fun i => le_trans (hpb_deg (F i)) (hdeg_le i)
      calc Z.ncard = Z0.ncard := hZ0_card.symm
        _ ≤ if d = 0 then 1 else 2 ^ (2 ^ (d - 1)) :=
            card_common_zeros_le d 2 m G hG_deg Z0 rfl hZ0_fin
        _ = bound d := rfl
        _ ≤ bound (min n (r - 2)) := bound_mono (le_min hd_le_n hd_le_r)
