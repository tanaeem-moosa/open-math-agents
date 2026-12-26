import OMAReductions.R_mo_500979_R1

/-!
Proof of `OMA.R_mo_500979_R1.H3`: ergodicity of 3D Brownian scaling `S f i t = 2 * f i (t / 4)`.

Strategy:
1. Establish a generic Dynkin π-λ mixing-extension lemma (`mixing_of_piSystem`): if a
   measure-preserving map `T` on a probability space `(Ω, P)` is strongly mixing on a
   generating π-system `C` (`P.real (A ∩ T^[n] ⁻¹' B) → P.real A * P.real B`), then `T` is
   strongly mixing on all measurable sets.
2. Prove 1D Brownian scaling `T1 g t = 2 * g (t / 4)` is strongly mixing on the π-system of
   `Iic`-square cylinders (`squareCylinders` with `C_Iic = {univ} ∪ {Iic a}`):
   - drop time `0` using `g 0 = 0` a.e. (`IsPreBrownianReal.eval_zero_ae_eq_zero`);
   - for `t_0 = t_max / 4^n < t_min`, approximate `A` by `ε`-shifted increment cylinders
     `A_lo, A_hi` which are independent of `T1^[n] ⁻¹' B` via `IsPreBrownianReal.indepFun_shift`;
   - bound `ν {|g t_0| > ε} ≤ t_0 / ε^2` by Chebyshev (`hB.covariance_eval` + `hB.integral_eval`)
     and `ν (A_hi \ A_lo) ≤ |I| * 2ε / √(2π(t_min / 2))` via the Gaussian PDF bound.
3. Extend 1D mixing to all measurable sets via `mixing_of_piSystem`.
4. Factor 3D mixing on product boxes `Set.univ.pi A` (`Fin 3 → ℝ≥0 → ℝ`) as the product of
   the three 1D limits, extend to all measurable sets via `mixing_of_piSystem`, and apply to
   an a.e. `S`-invariant set `s` to obtain `μ.real s = (μ.real s)^2`, hence `μ s = 0 ∨ μ s = 1`.
-/

namespace OMA.Proof_mo_500979_R1_H3

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

/-! ### Section 1: Generic Dynkin π-λ Mixing Extension -/

private lemma measurePreserving_iterate {α : Type*} [MeasurableSpace α] {P : Measure α}
    {T : α → α} (hT : MeasurePreserving T P P) :
    ∀ n : ℕ, MeasurePreserving T^[n] P P
  | 0 => MeasurePreserving.id P
  | n + 1 => by
    rw [Function.iterate_succ']
    exact hT.comp (measurePreserving_iterate hT n)

private lemma mixing_fix_left {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {T : α → α} (hT : MeasurePreserving T P P)
    {C : Set (Set α)} (hgen : (inferInstance : MeasurableSpace α) = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    {A : Set α} (hA : MeasurableSet A)
    (hbase : ∀ B ∈ C, Tendsto (fun n => P.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B))) :
    ∀ B : Set α, MeasurableSet B →
      Tendsto (fun n => P.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)) := by
  intro B hB
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
    simp
  | basic B hBC =>
    exact hbase B hBC
  | compl B hBm ih =>
    have hsplit : ∀ n, P.real (A ∩ T^[n] ⁻¹' Bᶜ) = P.real A - P.real (A ∩ T^[n] ⁻¹' B) := by
      intro n
      have hBm' : MeasurableSet (T^[n] ⁻¹' B) := (measurePreserving_iterate hT n).measurable hBm
      have hdisj : Disjoint (A ∩ T^[n] ⁻¹' B) (A ∩ T^[n] ⁻¹' Bᶜ) :=
        Disjoint.mono inter_subset_right inter_subset_right
          (by rw [preimage_compl]; exact disjoint_compl_right)
      have hunion : (A ∩ T^[n] ⁻¹' B) ∪ (A ∩ T^[n] ⁻¹' Bᶜ) = A := by
        rw [← inter_union_distrib_left, preimage_compl, union_compl_self, inter_univ]
      have hadd := measureReal_union (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _) hdisj (hA.inter hBm'.compl)
      rw [hunion] at hadd
      linarith
    simp_rw [hsplit]
    rw [measureReal_compl hBm, probReal_univ, mul_sub, mul_one]
    exact tendsto_const_nhds.sub ih
  | iUnion f hdisj hfm ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htsum : HasSum (fun k => P.real (f k)) (P.real (⋃ k, f k)) := by
      have h1 := measure_iUnion (μ := P) hdisj hfm
      have hne : ∀ k, P (f k) ≠ ⊤ := fun k => measure_ne_top P (f k)
      have hsum_ne : ∑' k, P (f k) ≠ ⊤ := by rw [← h1]; exact measure_ne_top P _
      have h2 := ENNReal.hasSum_toReal (f := fun k => P (f k)) hsum_ne
      rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top P (f k)), ← h1] at h2
      exact h2
    have htend_sum := htsum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend_sum
    obtain ⟨N, hN⟩ := htend_sum (ε / 4) (by linarith)
    have htail_le : P.real (⋃ k : {k : ℕ // N ≤ k}, f k.val) < ε / 4 := by
      have hpart : (⋃ k, f k) = (⋃ k ∈ Finset.range N, f k) ∪ (⋃ k : {k : ℕ // N ≤ k}, f k.val) := by
        ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, Subtype.exists]
        constructor
        · rintro ⟨k, hk⟩
          by_cases hlt : k < N
          · left; exact ⟨k, hlt, hk⟩
          · right; exact ⟨k, by omega, hk⟩
        · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩) <;> exact ⟨k, hk⟩
      have hdisj_ht : Disjoint (⋃ k ∈ Finset.range N, f k) (⋃ k : {k : ℕ // N ≤ k}, f k.val) := by
        rw [Set.disjoint_left]
        rintro x hx1 hx2
        simp only [mem_iUnion, Finset.mem_range, Subtype.exists] at hx1 hx2
        obtain ⟨k1, hk1, h1⟩ := hx1
        obtain ⟨k2, hk2, h2⟩ := hx2
        exact Set.disjoint_left.mp (hdisj (by omega : k1 ≠ k2)) h1 h2
      have hm_tail : MeasurableSet (⋃ k : {k : ℕ // N ≤ k}, f k.val) :=
        MeasurableSet.iUnion fun k => hfm k.val
      have hadd := measureReal_union (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _) hdisj_ht hm_tail
      rw [← hpart] at hadd
      have hfin_eq : P.real (⋃ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, P.real (f k) := by
        rw [measureReal_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun k _ => hfm k)]
      rw [hfin_eq] at hadd
      have hd := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hfin_tend : Tendsto (fun n => ∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) atTop
        (𝓝 (∑ k ∈ Finset.range N, P.real A * P.real (f k))) :=
      tendsto_finsetSum _ fun k _ => ih k
    rw [Metric.tendsto_atTop] at hfin_tend
    obtain ⟨M, hM⟩ := hfin_tend (ε / 2) (by linarith)
    refine ⟨M, fun n hn => ?_⟩
    have hpart_n : A ∩ T^[n] ⁻¹' (⋃ k, f k) =
        (⋃ k ∈ Finset.range N, A ∩ T^[n] ⁻¹' f k) ∪
          (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_union, Finset.mem_range,
        Subtype.exists]
      constructor
      · rintro ⟨hxA, k, hk⟩
        by_cases hlt : k < N
        · left; exact ⟨k, hlt, hxA, hk⟩
        · right; exact ⟨hxA, k, by omega, hk⟩
      · rintro (⟨k, _, hxA, hk⟩ | ⟨hxA, k, _, hk⟩) <;> exact ⟨hxA, k, hk⟩
    have hdisj_n : Disjoint (⋃ k ∈ Finset.range N, A ∩ T^[n] ⁻¹' f k)
        (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) := by
      rw [Set.disjoint_left]
      rintro x hx1 hx2
      simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage, Subtype.exists] at hx1 hx2
      obtain ⟨k1, hk1, _, h1⟩ := hx1
      obtain ⟨_, k2, hk2, h2⟩ := hx2
      exact Set.disjoint_left.mp (hdisj (by omega : k1 ≠ k2)) h1 h2
    have hm_tail_n : MeasurableSet (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) :=
      hA.inter ((measurePreserving_iterate hT n).measurable (MeasurableSet.iUnion fun k => hfm k.val))
    have hadd_n := measureReal_union (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _) hdisj_n hm_tail_n
    rw [← hpart_n] at hadd_n
    have hfin_n : P.real (⋃ k ∈ Finset.range N, A ∩ T^[n] ⁻¹' f k) =
        ∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k) := by
      refine measureReal_biUnion_finset ?_ fun k _ =>
        hA.inter ((measurePreserving_iterate hT n).measurable (hfm k))
      intro i _ j _ hij
      exact Disjoint.mono inter_subset_right inter_subset_right ((hdisj hij).preimage _)
    rw [hfin_n] at hadd_n
    have htail_n_le : P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) ≤
        P.real (⋃ k : {k : ℕ // N ≤ k}, f k.val) := by
      calc P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val))
          ≤ P.real (T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) := measureReal_mono inter_subset_right
        _ = P.real (⋃ k : {k : ℕ // N ≤ k}, f k.val) := by
            simp only [Measure.real, (measurePreserving_iterate hT n).measure_preimage
              (MeasurableSet.iUnion fun (k : {k : ℕ // N ≤ k}) => hfm k.1).nullMeasurableSet]
    have htail_n_nn : 0 ≤ P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) :=
      measureReal_nonneg
    have hA_le1 : P.real A ≤ 1 := by
      simpa [probReal_univ] using measureReal_mono (subset_univ A) (μ := P)
    have hA_nn : 0 ≤ P.real A := measureReal_nonneg
    have hsum_diff : |P.real A * P.real (⋃ k, f k) - ∑ k ∈ Finset.range N, P.real A * P.real (f k)| < ε / 4 := by
      rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hA_nn]
      have hd := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      have hmul := mul_le_mul_of_nonneg_right hA_le1 (abs_nonneg (P.real (⋃ k, f k) - ∑ k ∈ Finset.range N, P.real (f k)))
      linarith
    have hfin_diff := hM n hn
    rw [Real.dist_eq] at hfin_diff ⊢
    rw [hadd_n]
    have htri : |(∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) +
          P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) -
          P.real A * P.real (⋃ k, f k)| ≤
        |(∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) -
          ∑ k ∈ Finset.range N, P.real A * P.real (f k)| +
        |P.real A * P.real (⋃ k, f k) - ∑ k ∈ Finset.range N, P.real A * P.real (f k)| +
        |P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val))| := by
      have h1 := abs_add_le
        (((∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) -
            ∑ k ∈ Finset.range N, P.real A * P.real (f k)) +
          ((∑ k ∈ Finset.range N, P.real A * P.real (f k)) -
            P.real A * P.real (⋃ k, f k)))
        (P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)))
      have h2 := abs_add_le
        ((∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) -
            ∑ k ∈ Finset.range N, P.real A * P.real (f k))
        ((∑ k ∈ Finset.range N, P.real A * P.real (f k)) -
            P.real A * P.real (⋃ k, f k))
      rw [abs_sub_comm (∑ k ∈ Finset.range N, P.real A * P.real (f k))] at h2
      have heq : ((∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) -
            ∑ k ∈ Finset.range N, P.real A * P.real (f k)) +
          ((∑ k ∈ Finset.range N, P.real A * P.real (f k)) -
            P.real A * P.real (⋃ k, f k)) +
          P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) =
          (∑ k ∈ Finset.range N, P.real (A ∩ T^[n] ⁻¹' f k)) +
            P.real (A ∩ T^[n] ⁻¹' (⋃ k : {k : ℕ // N ≤ k}, f k.val)) -
            P.real A * P.real (⋃ k, f k) := by ring
      rw [heq] at h1
      linarith
    rw [abs_of_nonneg htail_n_nn] at htri
    linarith

private lemma mixing_fix_right {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {T : α → α} (hT : MeasurePreserving T P P)
    {C : Set (Set α)} (hgen : (inferInstance : MeasurableSpace α) = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    {B : Set α} (hB : MeasurableSet B)
    (hbase : ∀ A ∈ C, Tendsto (fun n => P.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B))) :
    ∀ A : Set α, MeasurableSet A →
      Tendsto (fun n => P.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)) := by
  intro A hA
  induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
    simp
  | basic A hAC =>
    exact hbase A hAC
  | compl A hAm ih =>
    have hsplit : ∀ n, P.real (Aᶜ ∩ T^[n] ⁻¹' B) = P.real B - P.real (A ∩ T^[n] ⁻¹' B) := by
      intro n
      have hBm' : MeasurableSet (T^[n] ⁻¹' B) := (measurePreserving_iterate hT n).measurable hB
      have hdisj : Disjoint (A ∩ T^[n] ⁻¹' B) (Aᶜ ∩ T^[n] ⁻¹' B) :=
        Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right
      have hunion : (A ∩ T^[n] ⁻¹' B) ∪ (Aᶜ ∩ T^[n] ⁻¹' B) = T^[n] ⁻¹' B := by
        rw [← union_inter_distrib_right, union_compl_self, univ_inter]
      have hadd := measureReal_union (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _) hdisj (hAm.compl.inter hBm')
      rw [hunion] at hadd
      have hpres : P.real (T^[n] ⁻¹' B) = P.real B := by
        simp only [Measure.real, (measurePreserving_iterate hT n).measure_preimage hB.nullMeasurableSet]
      linarith
    simp_rw [hsplit]
    rw [measureReal_compl hAm, probReal_univ, sub_mul, one_mul]
    exact tendsto_const_nhds.sub ih
  | iUnion f hdisj hfm ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htsum : HasSum (fun k => P.real (f k)) (P.real (⋃ k, f k)) := by
      have h1 := measure_iUnion (μ := P) hdisj hfm
      have hsum_ne : ∑' k, P (f k) ≠ ⊤ := by rw [← h1]; exact measure_ne_top P _
      have h2 := ENNReal.hasSum_toReal (f := fun k => P (f k)) hsum_ne
      rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top P (f k)), ← h1] at h2
      exact h2
    have htend_sum := htsum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend_sum
    obtain ⟨N, hN⟩ := htend_sum (ε / 4) (by linarith)
    have htail_le : P.real (⋃ k : {k : ℕ // N ≤ k}, f k.val) < ε / 4 := by
      have hpart : (⋃ k, f k) = (⋃ k ∈ Finset.range N, f k) ∪ (⋃ k : {k : ℕ // N ≤ k}, f k.val) := by
        ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, Subtype.exists]
        constructor
        · rintro ⟨k, hk⟩
          by_cases hlt : k < N
          · left; exact ⟨k, hlt, hk⟩
          · right; exact ⟨k, by omega, hk⟩
        · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩) <;> exact ⟨k, hk⟩
      have hdisj_ht : Disjoint (⋃ k ∈ Finset.range N, f k) (⋃ k : {k : ℕ // N ≤ k}, f k.val) := by
        rw [Set.disjoint_left]
        rintro x hx1 hx2
        simp only [mem_iUnion, Finset.mem_range, Subtype.exists] at hx1 hx2
        obtain ⟨k1, hk1, h1⟩ := hx1
        obtain ⟨k2, hk2, h2⟩ := hx2
        exact Set.disjoint_left.mp (hdisj (by omega : k1 ≠ k2)) h1 h2
      have hadd := measureReal_union (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _) hdisj_ht (MeasurableSet.iUnion fun k => hfm k.val)
      rw [← hpart, measureReal_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun k _ => hfm k)] at hadd
      have hd := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hfin_tend : Tendsto (fun n => ∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) atTop
        (𝓝 (∑ k ∈ Finset.range N, P.real (f k) * P.real B)) :=
      tendsto_finsetSum _ fun k _ => ih k
    rw [Metric.tendsto_atTop] at hfin_tend
    obtain ⟨M, hM⟩ := hfin_tend (ε / 2) (by linarith)
    refine ⟨M, fun n hn => ?_⟩
    have hpart_n : (⋃ k, f k) ∩ T^[n] ⁻¹' B =
        (⋃ k ∈ Finset.range N, f k ∩ T^[n] ⁻¹' B) ∪
          ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) := by
      ext x; simp only [mem_inter_iff, mem_iUnion, mem_union, Finset.mem_range, Subtype.exists]
      constructor
      · rintro ⟨⟨k, hk⟩, hxB⟩
        by_cases hlt : k < N
        · left; exact ⟨k, hlt, hk, hxB⟩
        · right; exact ⟨⟨k, by omega, hk⟩, hxB⟩
      · rintro (⟨k, _, hk, hxB⟩ | ⟨⟨k, _, hk⟩, hxB⟩) <;> exact ⟨⟨k, hk⟩, hxB⟩
    have hdisj_n : Disjoint (⋃ k ∈ Finset.range N, f k ∩ T^[n] ⁻¹' B)
        ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) := by
      rw [Set.disjoint_left]
      rintro x hx1 hx2
      simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, Subtype.exists] at hx1 hx2
      obtain ⟨k1, hk1, h1, _⟩ := hx1
      obtain ⟨⟨k2, hk2, h2⟩, _⟩ := hx2
      exact Set.disjoint_left.mp (hdisj (by omega : k1 ≠ k2)) h1 h2
    have hBm' : MeasurableSet (T^[n] ⁻¹' B) := (measurePreserving_iterate hT n).measurable hB
    have hadd_n := measureReal_union (h₁ := measure_ne_top P _) (h₂ := measure_ne_top P _) hdisj_n ((MeasurableSet.iUnion fun (k : {k : ℕ // N ≤ k}) => hfm k.1).inter hBm')
    rw [← hpart_n] at hadd_n
    have hfin_n : P.real (⋃ k ∈ Finset.range N, f k ∩ T^[n] ⁻¹' B) =
        ∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B) := by
      refine measureReal_biUnion_finset ?_ fun k _ => (hfm k).inter hBm'
      intro i _ j _ hij
      exact Disjoint.mono inter_subset_left inter_subset_left (hdisj hij)
    rw [hfin_n] at hadd_n
    have htail_n_le : P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) ≤
        P.real (⋃ k : {k : ℕ // N ≤ k}, f k.val) := measureReal_mono inter_subset_left
    have htail_n_nn : 0 ≤ P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) := measureReal_nonneg
    have hB_le1 : P.real B ≤ 1 := by
      simpa [probReal_univ] using measureReal_mono (subset_univ B) (μ := P)
    have hB_nn : 0 ≤ P.real B := measureReal_nonneg
    have hsum_diff : |P.real (⋃ k, f k) * P.real B - ∑ k ∈ Finset.range N, P.real (f k) * P.real B| < ε / 4 := by
      rw [← Finset.sum_mul, ← sub_mul, abs_mul, abs_of_nonneg hB_nn]
      have hd := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      have hmul := mul_le_mul_of_nonneg_left hB_le1 (abs_nonneg (P.real (⋃ k, f k) - ∑ k ∈ Finset.range N, P.real (f k)))
      linarith
    have hfin_diff := hM n hn
    rw [Real.dist_eq] at hfin_diff ⊢
    rw [hadd_n]
    have htri : |(∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) +
          P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) -
          P.real (⋃ k, f k) * P.real B| ≤
        |(∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) -
          ∑ k ∈ Finset.range N, P.real (f k) * P.real B| +
        |P.real (⋃ k, f k) * P.real B - ∑ k ∈ Finset.range N, P.real (f k) * P.real B| +
        |P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B)| := by
      have h1 := abs_add_le
        (((∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) -
            ∑ k ∈ Finset.range N, P.real (f k) * P.real B) +
          ((∑ k ∈ Finset.range N, P.real (f k) * P.real B) -
            P.real (⋃ k, f k) * P.real B))
        (P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B))
      have h2 := abs_add_le
        ((∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) -
            ∑ k ∈ Finset.range N, P.real (f k) * P.real B)
        ((∑ k ∈ Finset.range N, P.real (f k) * P.real B) -
            P.real (⋃ k, f k) * P.real B)
      rw [abs_sub_comm (∑ k ∈ Finset.range N, P.real (f k) * P.real B)] at h2
      have heq : ((∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) -
            ∑ k ∈ Finset.range N, P.real (f k) * P.real B) +
          ((∑ k ∈ Finset.range N, P.real (f k) * P.real B) -
            P.real (⋃ k, f k) * P.real B) +
          P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) =
          (∑ k ∈ Finset.range N, P.real (f k ∩ T^[n] ⁻¹' B)) +
            P.real ((⋃ k : {k : ℕ // N ≤ k}, f k.val) ∩ T^[n] ⁻¹' B) -
            P.real (⋃ k, f k) * P.real B := by ring
      rw [heq] at h1
      linarith
    rw [abs_of_nonneg htail_n_nn] at htri
    linarith

private lemma mixing_of_piSystem {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {T : α → α} (hT : MeasurePreserving T P P)
    {C : Set (Set α)} (hgen : (inferInstance : MeasurableSpace α) = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hmeasC : ∀ s ∈ C, MeasurableSet s)
    (hbase : ∀ A ∈ C, ∀ B ∈ C,
      Tendsto (fun n => P.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B))) :
    ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => P.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)) := by
  intro A B hA hB
  refine mixing_fix_right hT hgen hpi hB (fun A' hA'C => ?_) A hA
  exact mixing_fix_left hT hgen hpi (hmeasC A' hA'C) (hbase A' hA'C) B hB

/-! ### Section 2: `Iic`-Square Cylinders Generate `MeasurableSpace.pi` on `ℝ≥0 → ℝ` -/

private def C_Iic : Set (Set ℝ) :=
  {s | s = Set.univ ∨ ∃ a : ℝ, s = Set.Iic a}

private lemma isPiSystem_C_Iic : IsPiSystem C_Iic := by
  rintro s (rfl | ⟨a, rfl⟩) t (rfl | ⟨b, rfl⟩) _
  · left; simp
  · right; exact ⟨b, by simp⟩
  · right; exact ⟨a, by simp⟩
  · right; exact ⟨min a b, by simp [Iic_inter_Iic]⟩

private lemma measurableSet_of_mem_C_Iic {s : Set ℝ} (hs : s ∈ C_Iic) : MeasurableSet s := by
  rcases hs with rfl | ⟨a, rfl⟩
  · exact MeasurableSet.univ
  · exact measurableSet_Iic

private def P_Iic : Set (Set (ℝ≥0 → ℝ)) :=
  squareCylinders fun _ : ℝ≥0 => C_Iic

private lemma isPiSystem_P_Iic : IsPiSystem P_Iic :=
  isPiSystem_squareCylinders (fun _ => isPiSystem_C_Iic) (fun _ => Or.inl rfl)

private lemma measurableSet_of_mem_P_Iic {A : Set (ℝ≥0 → ℝ)} (hA : A ∈ P_Iic) : MeasurableSet A := by
  rcases hA with ⟨I, S, hS, rfl⟩
  exact MeasurableSet.pi (Finset.countable_toSet _) fun t _ => measurableSet_of_mem_C_Iic (hS t (mem_univ t))

private lemma generateFrom_P_Iic :
    (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) = MeasurableSpace.generateFrom P_Iic := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have hb : (Real.measurableSpace : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
      borel_eq_generateFrom_Iic ℝ
    change MeasurableSpace.comap (fun b : ℝ≥0 → ℝ => b t) Real.measurableSpace ≤ _
    rw [hb, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    classical
    refine ⟨{t}, fun r => if r = t then Iic a else univ, fun r _ => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl rfl
    · ext g; simp
  · exact MeasurableSpace.generateFrom_le fun A hA => measurableSet_of_mem_P_Iic hA

/-! ### Section 3: Gaussian Bounds and 1D Brownian Scaling Mixing -/

private lemma gaussianReal_Ioc_le {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ioc a b) ≤ (b - a) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
  rw [Measure.real, gaussianReal_of_var_ne_zero 0 hv, withDensity_apply' _ (Ioc a b)]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 v x ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
    intro x
    rw [gaussianPDF, gaussianPDFReal]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg (x - 0)]) (by linarith)
    calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hpos
      _ = 1 / Real.sqrt (2 * Real.pi * (v : ℝ)) := by ring
  have hle : ∫⁻ x in Ioc a b, gaussianPDF 0 v x ≤
      ENNReal.ofReal ((b - a) / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
    calc ∫⁻ x in Ioc a b, gaussianPDF 0 v x
        ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) :=
          setLIntegral_mono' measurableSet_Ioc fun x _ => hpdf_le x
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) * volume (Ioc a b) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) * ENNReal.ofReal (b - a) := by
          rw [Real.volume_Ioc]
      _ = ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi * (v : ℝ))) * (b - a)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((b - a) / Real.sqrt (2 * Real.pi * (v : ℝ))) := by ring_nf
  calc (∫⁻ x in Ioc a b, gaussianPDF 0 v x).toReal
      ≤ (ENNReal.ofReal ((b - a) / Real.sqrt (2 * Real.pi * (v : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = (b - a) / Real.sqrt (2 * Real.pi * (v : ℝ)) :=
        ENNReal.toReal_ofReal (div_nonneg (by linarith) (Real.sqrt_nonneg _))

private lemma preBrownian_chebyshev {ν : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure ν]
    (hB : IsPreBrownianReal (fun t (g : ℝ≥0 → ℝ) => g t) ν) (t₀ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ν.real {g : ℝ≥0 → ℝ | ε < |g t₀|} ≤ (t₀ : ℝ) / ε ^ 2 := by
  have hmem2 : MemLp (fun g : ℝ≥0 → ℝ => g t₀) 2 ν :=
    (hB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two
  have hint_sq : Integrable (fun g : ℝ≥0 → ℝ => (g t₀) ^ 2) ν := hmem2.integrable_sq
  have hsq_eq : ∫ g : ℝ≥0 → ℝ, (g t₀) ^ 2 ∂ν = (t₀ : ℝ) := by
    have hcov := hB.covariance_eval t₀ t₀
    rw [min_self, covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two
        (hB.isGaussianProcess.hasGaussianLaw_eval t₀).memLp_two, hB.integral_eval t₀] at hcov
    simpa [pow_two] using hcov
  let E : Set (ℝ≥0 → ℝ) := {g : ℝ≥0 → ℝ | ε < |g t₀|}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_pi_apply t₀).abs
  have hbound : ε ^ 2 * ν.real E ≤ ∫ g in E, (g t₀) ^ 2 ∂ν := by
    calc ε ^ 2 * ν.real E
        = ∫ _ in E, ε ^ 2 ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ g in E, (g t₀) ^ 2 ∂ν := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν E))
            hint_sq.integrableOn hEm fun g hg => ?_
          have h1 : ε < |g t₀| := hg
          have h2 : ε ^ 2 ≤ |g t₀| ^ 2 := by nlinarith
          rwa [sq_abs] at h2
  have hle_tot : ∫ g in E, (g t₀) ^ 2 ∂ν ≤ ∫ g, (g t₀) ^ 2 ∂ν :=
    setIntegral_le_integral hint_sq (ae_of_all _ fun g => sq_nonneg _)
  rw [hsq_eq] at hle_tot
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  linarith

private noncomputable def T1 (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  2 * g (t / 4)

private lemma T1_iterate (n : ℕ) (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    T1^[n] g t = (2 : ℝ) ^ n * g (t / 4 ^ n) := by
  induction n generalizing g t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', T1, ih]
    have hdiv : t / 4 / 4 ^ n = t / 4 ^ (n + 1) := by
      rw [div_div, pow_succ']
    rw [hdiv]
    ring

private lemma T1_measurePreserving {ν : Measure (ℝ≥0 → ℝ)}
    (hν : IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily) :
    MeasurePreserving T1 ν ν := by
  haveI : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have hT1_meas : Measurable T1 :=
    measurable_pi_lambda _ fun t => measurable_const.mul (measurable_pi_apply (t / 4))
  have hB : IsPreBrownianReal (fun t (g : ℝ≥0 → ℝ) => g t) ν :=
    ⟨fun I => ⟨(measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable, hν I⟩⟩
  have hB_scaled : IsPreBrownianReal (fun t (g : ℝ≥0 → ℝ) => 2 * g (t / 4)) ν := by
    have hc : ((1 / 4 : NNReal) : NNReal) ≠ 0 := by norm_num
    have hsm := hB.smul hc
    have heq : (fun t (g : ℝ≥0 → ℝ) => (√((1 / 4 : NNReal) : ℝ))⁻¹ * g ((1 / 4 : NNReal) * t)) =
        fun t g => 2 * g (t / 4) := by
      funext t g
      have hsqrt : (√((1 / 4 : NNReal) : ℝ))⁻¹ = (2 : ℝ) := by
        have h1 : ((1 / 4 : NNReal) : ℝ) = (1 / 2 : ℝ) ^ 2 := by push_cast; norm_num
        rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      have hmul : (1 / 4 : NNReal) * t = t / 4 := by rw [one_div, inv_mul_eq_div]
      rw [hsqrt, hmul]
    rwa [heq] at hsm
  have hν_map : IsProjectiveLimit (ν.map T1) ProbabilityTheory.BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (g := I.restrict) (measurable_pi_lambda _ fun _ => measurable_pi_apply _) hT1_meas]
    exact (hB_scaled.hasLaw I).map_eq
  exact ⟨hT1_meas, IsProjectiveLimit.unique hν_map hν⟩

private lemma mixing_1d_cylinders {ν : Measure (ℝ≥0 → ℝ)}
    (hν : IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily)
    {A B : Set (ℝ≥0 → ℝ)} (hA : A ∈ P_Iic) (hB_mem : B ∈ P_Iic) :
    Tendsto (fun n => ν.real (A ∩ T1^[n] ⁻¹' B)) atTop (𝓝 (ν.real A * ν.real B)) := by
  classical
  haveI : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have hT1 : MeasurePreserving T1 ν ν := T1_measurePreserving hν
  have hB : IsPreBrownianReal (fun t (g : ℝ≥0 → ℝ) => g t) ν :=
    ⟨fun I => ⟨(measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable, hν I⟩⟩
  rcases hA with ⟨I, S, hS, rfl⟩
  rcases hB_mem with ⟨J, U, hU, rfl⟩
  -- Reduce `A` to a finite intersection of `{g | g t ≤ a t}` over strictly positive times `Ipos`
  -- (or an a.e. empty set if `0 ∈ I` and `0 ∉ S 0`).
  by_cases h0_empty : (0 : ℝ≥0) ∈ I ∧ (0 : ℝ) ∉ S 0
  · have hzero : ν ((I : Set ℝ≥0).pi S) = 0 := by
      have hsub : (I : Set ℝ≥0).pi S ⊆ {g : ℝ≥0 → ℝ | g 0 ≠ 0} := by
        intro g hg h0
        exact h0_empty.2 (h0 ▸ hg 0 h0_empty.1)
      exact measure_mono_null hsub (ae_iff.mp hB.eval_zero_ae_eq_zero)
    have hzero_r : ν.real ((I : Set ℝ≥0).pi S) = 0 := by simp [Measure.real, hzero]
    have hzero_n : ∀ n, ν.real ((I : Set ℝ≥0).pi S ∩ T1^[n] ⁻¹' (J : Set ℝ≥0).pi U) = 0 := by
      intro n
      have hle := measureReal_mono (inter_subset_left (s := (I : Set ℝ≥0).pi S)
        (t := T1^[n] ⁻¹' (J : Set ℝ≥0).pi U)) (μ := ν)
      have hnn : 0 ≤ ν.real ((I : Set ℝ≥0).pi S ∩ T1^[n] ⁻¹' (J : Set ℝ≥0).pi U) := measureReal_nonneg
      linarith
    simp [hzero_r, hzero_n]
  · -- Replace `A` by `Apos = ⋂ t ∈ Ipos, {g | g t ≤ a t}` with `Ipos ⊆ (0, ∞)` and `A =ᵐ Apos`!
    let Ipos : Finset ℝ≥0 := I.filter fun t => t ≠ 0 ∧ ∃ a : ℝ, S t = Iic a
    let a : ℝ≥0 → ℝ := fun t =>
      if h : ∃ x : ℝ, S t = Iic x then Classical.choose h else 0
    have hSa : ∀ t ∈ Ipos, S t = Iic (a t) := by
      intro t ht
      have h2 := (Finset.mem_filter.mp ht).2.2
      simp only [a, dif_pos h2]
      exact Classical.choose_spec h2
    let Apos : Set (ℝ≥0 → ℝ) := ⋂ t ∈ Ipos, {g : ℝ≥0 → ℝ | g t ≤ a t}
    have hA_ae : (I : Set ℝ≥0).pi S =ᵐ[ν] Apos := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with g hg0
      apply propext
      change g ∈ (I : Set ℝ≥0).pi S ↔ g ∈ Apos
      simp only [Set.mem_pi, Finset.mem_coe, Apos, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hg t ht
        have hmem := (Finset.mem_filter.mp ht).1
        have hst := hSa t ht
        simpa [hst] using hg t hmem
      · intro hg t ht
        by_cases ht0 : t = 0
        · subst ht0
          rw [hg0]
          by_contra hnot
          exact h0_empty ⟨ht, hnot⟩
        · rcases hS t (mem_univ t) with huniv | ⟨x, hx⟩
          · rw [huniv]; trivial
          · have htp : t ∈ Ipos := Finset.mem_filter.mpr ⟨ht, ht0, ⟨x, hx⟩⟩
            have hst := hSa t htp
            rw [hst]
            exact hg t htp
    have hA_eq : ν.real ((I : Set ℝ≥0).pi S) = ν.real Apos := by
      simp only [Measure.real, measure_congr hA_ae]
    have hAn_eq : ∀ n, ν.real ((I : Set ℝ≥0).pi S ∩ T1^[n] ⁻¹' (J : Set ℝ≥0).pi U) =
        ν.real (Apos ∩ T1^[n] ⁻¹' (J : Set ℝ≥0).pi U) := fun n => by
      simp only [Measure.real]
      exact congrArg ENNReal.toReal (measure_congr (hA_ae.inter EventuallyEq.rfl))
    simp_rw [hAn_eq, hA_eq]
    -- Trivial cases: `Ipos = ∅` or `J = ∅`
    by_cases hI_empty : Ipos = ∅
    · have hAu : Apos = univ := by simp [Apos, hI_empty]
      rw [hAu, probReal_univ, one_mul]
      have hBm : MeasurableSet ((J : Set ℝ≥0).pi U) :=
        measurableSet_of_mem_P_Iic ⟨J, U, hU, rfl⟩
      have hconst : ∀ n, ν.real (univ ∩ T1^[n] ⁻¹' (J : Set ℝ≥0).pi U) = ν.real ((J : Set ℝ≥0).pi U) := by
        intro n
        rw [univ_inter]
        simp only [Measure.real, (measurePreserving_iterate hT1 n).measure_preimage hBm.nullMeasurableSet]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · by_cases hJ_empty : J = ∅
      · have hBu : (J : Set ℝ≥0).pi U = univ := by simp [hJ_empty]
        simp [hBu, probReal_univ]
      · -- Main case: `Ipos.Nonempty` (all `t > 0`) and `J.Nonempty`!
        have hI_ne : Ipos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI_empty
        have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ_empty
        let tMin : ℝ≥0 := Ipos.min' hI_ne
        let tMax : ℝ≥0 := J.max' hJ_ne
        have htMin_pos : 0 < tMin := by
          have hm := Finset.min'_mem Ipos hI_ne
          exact pos_iff_ne_zero.mpr (Finset.mem_filter.mp hm).2.1
        have hBm : MeasurableSet ((J : Set ℝ≥0).pi U) :=
          measurableSet_of_mem_P_Iic ⟨J, U, hU, rfl⟩
        rw [Metric.tendsto_atTop]
        intro δ hδ
        -- Choose `ε > 0` small enough so the Gaussian boundary layer is `< δ / 4`.
        let C_gauss : ℝ := (Ipos.card : ℝ) * (2 / Real.sqrt (Real.pi * (tMin : ℝ)))
        have hCg_nn : 0 ≤ C_gauss := by positivity
        let ε : ℝ := δ / (4 * (C_gauss + 1))
        have hε : 0 < ε := by positivity
        -- Choose `N` so that for all `n ≥ N`, `tMax / 4^n ≤ tMin / 2` and `(tMax / 4^n) / ε^2 < δ / 8`.
        have htend0 : Tendsto (fun n : ℕ => ((tMax : ℝ) / (4 : ℝ) ^ n)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have h2 : (fun n : ℕ => (tMax : ℝ) / (4 : ℝ) ^ n) = fun n => (tMax : ℝ) * (1 / 4 : ℝ) ^ n := by
            funext n; rw [one_div_pow, mul_one_div]
          rw [h2]
          simpa using h1.const_mul (tMax : ℝ)
        have hev1 : ∀ᶠ n : ℕ in atTop, (tMax : ℝ) / (4 : ℝ) ^ n < (tMin : ℝ) / 2 :=
          htend0.eventually (gt_mem_nhds (by have : (0 : ℝ) < tMin := NNReal.coe_pos.mpr htMin_pos; linarith))
        have hev2 : ∀ᶠ n : ℕ in atTop, (tMax : ℝ) / (4 : ℝ) ^ n < (δ / 8) * ε ^ 2 :=
          htend0.eventually (gt_mem_nhds (by positivity))
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨hn1, hn2⟩ := hN n hn
        let t0 : ℝ≥0 := tMax / 4 ^ n
        have ht0_coe : (t0 : ℝ) = (tMax : ℝ) / (4 : ℝ) ^ n := by
          simp [t0]
        have ht0_lt : t0 < tMin := by
          rw [← NNReal.coe_lt_coe, ht0_coe]
          have : (0 : ℝ) < tMin := NNReal.coe_pos.mpr htMin_pos
          linarith
        -- Define shifted cylinders `Alo` and `Ahi` depending only on `g(t0 + u) - g(t0)`.
        let Alo : Set (ℝ≥0 → ℝ) := ⋂ t ∈ Ipos, {g : ℝ≥0 → ℝ | g t - g t0 ≤ a t - ε}
        let Ahi : Set (ℝ≥0 → ℝ) := ⋂ t ∈ Ipos, {g : ℝ≥0 → ℝ | g t - g t0 ≤ a t + ε}
        let Bad : Set (ℝ≥0 → ℝ) := {g : ℝ≥0 → ℝ | ε < |g t0|}
        let B_n : Set (ℝ≥0 → ℝ) := T1^[n] ⁻¹' (J : Set ℝ≥0).pi U
        have hBn_eq : ν.real B_n = ν.real ((J : Set ℝ≥0).pi U) := by
          simp only [B_n, Measure.real, (measurePreserving_iterate hT1 n).measure_preimage hBm.nullMeasurableSet]
        -- Independence of `Alo` and `Ahi` from `B_n` via `hB.indepFun_shift t0`!
        have hind := hB.indepFun_shift t0
        have hBn_pre : ∃ E : Set (Set.Iic t0 → ℝ), MeasurableSet E ∧
            B_n = (fun (g : ℝ≥0 → ℝ) (r : Set.Iic t0) => g r) ⁻¹' E := by
          refine ⟨⋂ t : J, {h : Set.Iic t0 → ℝ |
              (2 : ℝ) ^ n * h ⟨t.1 / 4 ^ n, by
                have hle : t.1 ≤ tMax := Finset.le_max' J t.1 t.2
                exact div_le_div_of_nonneg_right hle (by positivity)⟩ ∈ U t.1}, ?_, ?_⟩
          · refine MeasurableSet.iInter fun t => ?_
            have hmU : MeasurableSet (U t.1) := measurableSet_of_mem_C_Iic (hU t.1 (mem_univ t.1))
            exact (measurable_const.mul (measurable_pi_apply _)) hmU
          · ext g
            simp only [B_n, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_iInter, Subtype.forall,
              mem_ofPred_eq, T1_iterate]
        have hShift_pre : ∀ c : ℝ, ∃ F : Set (ℝ≥0 → ℝ), MeasurableSet F ∧
            (⋂ t ∈ Ipos, {g : ℝ≥0 → ℝ | g t - g t0 ≤ a t + c}) =
              (fun (g : ℝ≥0 → ℝ) (u : ℝ≥0) => g (t0 + u) - g t0) ⁻¹' F := by
          intro c
          refine ⟨⋂ t ∈ Ipos, {h : ℝ≥0 → ℝ | h (t - t0) ≤ a t + c}, ?_, ?_⟩
          · refine MeasurableSet.biInter (Finset.countable_toSet Ipos) fun t _ => ?_
            exact measurableSet_le (measurable_pi_apply (t - t0)) measurable_const
          · ext g
            simp only [mem_iInter, mem_setOf_eq, mem_preimage]
            refine forall₂_congr fun t ht => ?_
            have htle : t0 ≤ t := ht0_lt.le.trans (Finset.min'_le Ipos t ht)
            rw [add_tsub_cancel_of_le htle]
        obtain ⟨EB, hEBm, hEB_eq⟩ := hBn_pre
        obtain ⟨Flo, hFlom, hFlo_eq⟩ := hShift_pre (-ε)
        obtain ⟨Fhi, hFhim, hFhi_eq⟩ := hShift_pre ε
        have hAlo_eq : Alo = (fun (g : ℝ≥0 → ℝ) (u : ℝ≥0) => g (t0 + u) - g t0) ⁻¹' Flo := by
          simpa [Alo, sub_eq_add_neg] using hFlo_eq
        have hAhi_eq : Ahi = (fun (g : ℝ≥0 → ℝ) (u : ℝ≥0) => g (t0 + u) - g t0) ⁻¹' Fhi := hFhi_eq
        have hind_lo : ν.real (Alo ∩ B_n) = ν.real Alo * ν.real B_n := by
          rw [hAlo_eq, hEB_eq]
          simp only [Measure.real, hind.measure_inter_preimage_eq_mul _ _ hFlom hEBm, ENNReal.toReal_mul]
        have hind_hi : ν.real (Ahi ∩ B_n) = ν.real Ahi * ν.real B_n := by
          rw [hAhi_eq, hEB_eq]
          simp only [Measure.real, hind.measure_inter_preimage_eq_mul _ _ hFhim hEBm, ENNReal.toReal_mul]
        -- Set inclusions:
        have hsub1 : Apos ⊆ Ahi ∪ Bad := by
          intro g hg
          by_cases hb : g ∈ Bad
          · exact Or.inr hb
          · left
            simp only [Bad, mem_setOf_eq, not_lt, abs_le] at hb
            simp only [Apos, Ahi, mem_iInter, mem_setOf_eq] at hg ⊢
            intro t ht; linarith [hg t ht]
        have hsub2 : Alo ⊆ Apos ∪ Bad := by
          intro g hg
          by_cases hb : g ∈ Bad
          · exact Or.inr hb
          · left
            simp only [Bad, mem_setOf_eq, not_lt, abs_le] at hb
            simp only [Apos, Alo, mem_iInter, mem_setOf_eq] at hg ⊢
            intro t ht; linarith [hg t ht]
        have hsub_diff : Ahi \ Alo ⊆ ⋃ t ∈ Ipos, {g : ℝ≥0 → ℝ | g t - g t0 ∈ Ioc (a t - ε) (a t + ε)} := by
          intro g ⟨hhi, hnotlo⟩
          simp only [Alo, mem_iInter, mem_ofPred_eq, not_forall, not_le] at hnotlo
          obtain ⟨t, ht, hgt⟩ := hnotlo
          simp only [Ahi, mem_iInter, mem_ofPred_eq] at hhi
          simp only [mem_iUnion, mem_ofPred_eq, mem_Ioc]
          exact ⟨t, ht, hgt, hhi t ht⟩
        -- Bound `ν.real Bad < δ / 8` and `ν.real (Ahi \ Alo) ≤ δ / 4`.
        have hBad_le : ν.real Bad < δ / 8 := by
          have hch := preBrownian_chebyshev hB t0 hε
          rw [ht0_coe] at hch
          have h2 : (tMax : ℝ) / (4 : ℝ) ^ n / ε ^ 2 < δ / 8 := (div_lt_iff₀ (sq_pos_of_pos hε)).mpr hn2
          linarith
        have hLayer_le : ν.real (Ahi \ Alo) ≤ δ / 4 := by
          have hstep1 : ν.real (Ahi \ Alo) ≤
              ∑ t ∈ Ipos, ν.real {g : ℝ≥0 → ℝ | g t - g t0 ∈ Ioc (a t - ε) (a t + ε)} := by
            calc ν.real (Ahi \ Alo)
                ≤ ν.real (⋃ t ∈ Ipos, {g : ℝ≥0 → ℝ | g t - g t0 ∈ Ioc (a t - ε) (a t + ε)}) :=
                  measureReal_mono (h₂ := measure_ne_top ν _) hsub_diff
              _ ≤ ∑ t ∈ Ipos, ν.real {g : ℝ≥0 → ℝ | g t - g t0 ∈ Ioc (a t - ε) (a t + ε)} :=
                  measureReal_biUnion_finset_le _ _
          have hper_t : ∀ t ∈ Ipos,
              ν.real {g : ℝ≥0 → ℝ | g t - g t0 ∈ Ioc (a t - ε) (a t + ε)} ≤
                2 * ε / Real.sqrt (Real.pi * (tMin : ℝ)) := by
            intro t ht
            have hlaw := hB.hasLaw_sub t t0
            have hmeas_Ioc : MeasurableSet (Ioc (a t - ε) (a t + ε)) := measurableSet_Ioc
            have hdist_eq : nndist (t : ℝ) (t0 : ℝ) = t - t0 := by
              have htle : (t0 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (ht0_lt.le.trans (Finset.min'_le Ipos t ht))
              ext
              simp only [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htle),
                NNReal.coe_sub (ht0_lt.le.trans (Finset.min'_le Ipos t ht))]
            have hv_pos : (0 : ℝ) < ((t - t0 : ℝ≥0) : ℝ) := by
              have htle : t0 ≤ t := ht0_lt.le.trans (Finset.min'_le Ipos t ht)
              rw [NNReal.coe_sub htle]
              have h1 : (tMin : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (Finset.min'_le Ipos t ht)
              have h2 : (t0 : ℝ) < (tMin : ℝ) / 2 := by rw [ht0_coe]; exact hn1
              have h3 : (0 : ℝ) < (tMin : ℝ) := NNReal.coe_pos.mpr htMin_pos
              linarith
            have hv_ne : t - t0 ≠ 0 := by
              intro h0; rw [h0] at hv_pos; simp at hv_pos
            have hlaw_eq : ν.real {g : ℝ≥0 → ℝ | g t - g t0 ∈ Ioc (a t - ε) (a t + ε)} =
                (gaussianReal 0 (t - t0)).real (Ioc (a t - ε) (a t + ε)) := by
              have hmap : ν.map (fun g : ℝ≥0 → ℝ => g t - g t0) = gaussianReal 0 (t - t0) := by
                rw [← hdist_eq]; exact hlaw.map_eq
              have hm : Measurable (fun g : ℝ≥0 → ℝ => g t - g t0) :=
                (measurable_pi_apply t).sub (measurable_pi_apply t0)
              simp only [Measure.real]
              rw [← hmap, Measure.map_apply hm hmeas_Ioc]
              rfl
            rw [hlaw_eq]
            have hg_le := gaussianReal_Ioc_le hv_ne (a t - ε) (a t + ε) (by linarith)
            have h2eps : a t + ε - (a t - ε) = 2 * ε := by ring
            rw [h2eps] at hg_le
            have hden : Real.sqrt (Real.pi * (tMin : ℝ)) ≤ Real.sqrt (2 * Real.pi * ((t - t0 : ℝ≥0) : ℝ)) := by
              apply Real.sqrt_le_sqrt
              have htle : t0 ≤ t := ht0_lt.le.trans (Finset.min'_le Ipos t ht)
              rw [NNReal.coe_sub htle]
              have h1 : (tMin : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (Finset.min'_le Ipos t ht)
              have h2 : (t0 : ℝ) < (tMin : ℝ) / 2 := by rw [ht0_coe]; exact hn1
              have hpi : 0 < Real.pi := Real.pi_pos
              nlinarith
            have hden_pos : 0 < Real.sqrt (Real.pi * (tMin : ℝ)) :=
              Real.sqrt_pos.mpr (mul_pos Real.pi_pos (NNReal.coe_pos.mpr htMin_pos))
            exact hg_le.trans (div_le_div_of_nonneg_left (by linarith) hden_pos hden)
          have hstep2 := Finset.sum_le_sum hper_t
          rw [Finset.sum_const, nsmul_eq_mul] at hstep2
          have hstep3 : (Ipos.card : ℝ) * (2 * ε / Real.sqrt (Real.pi * (tMin : ℝ))) = C_gauss * ε := by
            dsimp only [C_gauss]; ring
          have hstep4 : C_gauss * ε ≤ δ / 4 := by
            dsimp only [ε]
            have hpos : 0 < C_gauss + 1 := by linarith
            rw [mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith
          linarith
        -- Combine bounds for `|ν.real (Apos ∩ B_n) - ν.real Apos * ν.real ((J : Set ℝ≥0).pi U)| < δ`!
        have hAhi_sub : ν.real Ahi ≤ ν.real Alo + ν.real (Ahi \ Alo) := by
          have hcov : Ahi ⊆ Alo ∪ (Ahi \ Alo) := fun g hg => by
            by_cases h : g ∈ Alo
            · exact Or.inl h
            · exact Or.inr ⟨hg, h⟩
          exact (measureReal_mono hcov).trans (measureReal_union_le _ _)
        have hApos_hi : ν.real Apos ≤ ν.real Ahi + ν.real Bad :=
          (measureReal_mono hsub1).trans (measureReal_union_le _ _)
        have hAlo_pos : ν.real Alo ≤ ν.real Apos + ν.real Bad :=
          (measureReal_mono hsub2).trans (measureReal_union_le _ _)
        have hAB_hi : ν.real (Apos ∩ B_n) ≤ ν.real (Ahi ∩ B_n) + ν.real Bad := by
          have hsub : Apos ∩ B_n ⊆ (Ahi ∩ B_n) ∪ Bad := fun g ⟨h1, h2⟩ => by
            rcases hsub1 h1 with h | h
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr h
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        have hAB_lo : ν.real (Alo ∩ B_n) ≤ ν.real (Apos ∩ B_n) + ν.real Bad := by
          have hsub : Alo ∩ B_n ⊆ (Apos ∩ B_n) ∪ Bad := fun g ⟨h1, h2⟩ => by
            rcases hsub2 h1 with h | h
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr h
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        have hB_le1 : ν.real ((J : Set ℝ≥0).pi U) ≤ 1 := by
          simpa [probReal_univ] using measureReal_mono (subset_univ _) (μ := ν)
        have hB_nn : 0 ≤ ν.real ((J : Set ℝ≥0).pi U) := measureReal_nonneg
        rw [hind_lo, hBn_eq] at hAB_lo
        rw [hind_hi, hBn_eq] at hAB_hi
        rw [Real.dist_eq, abs_lt]
        constructor <;> nlinarith

private lemma mixing_1d {ν : Measure (ℝ≥0 → ℝ)}
    (hν : IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily)
    {A B : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => ν.real (A ∩ T1^[n] ⁻¹' B)) atTop (𝓝 (ν.real A * ν.real B)) := by
  haveI : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  exact mixing_of_piSystem (T1_measurePreserving hν) generateFrom_P_Iic isPiSystem_P_Iic
    (fun _ hs => measurableSet_of_mem_P_Iic hs)
    (fun _ hA' _ hB' => mixing_1d_cylinders hν hA' hB') A B hA hB

/-! ### Section 4: Lift Mixing to 3D Product Measure and Prove Ergodicity `H3` -/

theorem proof_H3 : OMA.R_mo_500979_R1.H3 := by
  intro ν hν μ S hS_mp s hs hinv
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hS_iter : ∀ (n : ℕ) (f : Fin 3 → ℝ≥0 → ℝ) (i : Fin 3), S^[n] f i = T1^[n] (f i) := by
    intro n
    induction n with
    | zero => intro f i; rfl
    | succ n ih =>
      intro f i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change T1 (S^[n] f i) = T1 (T1^[n] (f i))
      rw [ih]
  -- Define product-box π-system on `Fin 3 → ℝ≥0 → ℝ`.
  let C3 : Set (Set (Fin 3 → ℝ≥0 → ℝ)) :=
    (Set.pi Set.univ) '' Set.univ.pi (fun _ : Fin 3 => {E : Set (ℝ≥0 → ℝ) | MeasurableSet E})
  have hgen3 : (inferInstance : MeasurableSpace (Fin 3 → ℝ≥0 → ℝ)) =
      MeasurableSpace.generateFrom C3 := by
    simpa [C3] using (generateFrom_pi (α := fun _ : Fin 3 => (ℝ≥0 → ℝ))).symm
  have hpi3 : IsPiSystem C3 := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
    refine ⟨fun i => A i ∩ B i, fun i _ => ?_, ?_⟩
    · have hAi : MeasurableSet (A i) := hA i (mem_univ i)
      have hBi : MeasurableSet (B i) := hB i (mem_univ i)
      exact hAi.inter hBi
    · ext f; simp [Set.mem_pi, forall_and]
  have hmeas3 : ∀ E ∈ C3, MeasurableSet E := by
    rintro _ ⟨A, hA, rfl⟩
    exact MeasurableSet.univ_pi fun i => hA i (mem_univ i)
  have hmix3_boxes : ∀ A ∈ C3, ∀ B ∈ C3,
      Tendsto (fun n => μ.real (A ∩ S^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    have hpre : ∀ n, S^[n] ⁻¹' (Set.univ.pi B) = Set.univ.pi (fun i => T1^[n] ⁻¹' B i) := by
      intro n; ext f; simp [hS_iter]
    have hmeas_inter : ∀ n, μ.real (Set.univ.pi A ∩ S^[n] ⁻¹' Set.univ.pi B) =
        ∏ i : Fin 3, ν.real (A i ∩ T1^[n] ⁻¹' B i) := by
      intro n
      rw [hpre n, ← pi_inter_distrib]
      simp only [Measure.real, μ, Measure.pi_pi, ENNReal.toReal_prod]
    have hmeas_prod : μ.real (Set.univ.pi A) * μ.real (Set.univ.pi B) =
        ∏ i : Fin 3, (ν.real (A i) * ν.real (B i)) := by
      simp only [Measure.real, μ, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    simp_rw [hmeas_inter, hmeas_prod]
    exact tendsto_finsetProd _ fun i _ => mixing_1d hν (hA i (mem_univ i)) (hB i (mem_univ i))
  have hmix3 := mixing_of_piSystem hS_mp hgen3 hpi3 hmeas3 hmix3_boxes s s hs hs
  -- Since `S f ∈ s ↔ f ∈ s` a.e., `S^[n] f ∈ s ↔ f ∈ s` a.e. for all `n`.
  have hinv_iter : ∀ n : ℕ, ∀ᵐ f ∂μ, S^[n] f ∈ s ↔ f ∈ s := by
    intro n
    induction n with
    | zero => exact ae_of_all _ fun _ => Iff.rfl
    | succ n ih =>
      have h1 : ∀ᵐ f ∂μ, S (S^[n] f) ∈ s ↔ S^[n] f ∈ s :=
        (measurePreserving_iterate hS_mp n).quasiMeasurePreserving.ae hinv
      filter_upwards [h1, ih] with f hf1 hf2
      rw [Function.iterate_succ_apply']
      exact hf1.trans hf2
  have hconst : ∀ n : ℕ, μ.real (s ∩ S^[n] ⁻¹' s) = μ.real s := by
    intro n
    have hae : (s ∩ S^[n] ⁻¹' s : Set _) =ᵐ[μ] s := by
      filter_upwards [hinv_iter n] with f hf
      exact propext ⟨fun h => h.1, fun h => ⟨h, hf.mpr h⟩⟩
    simp only [Measure.real, measure_congr hae]
  simp_rw [hconst] at hmix3
  have heq : μ.real s = μ.real s * μ.real s :=
    tendsto_nhds_unique tendsto_const_nhds hmix3
  have h01 : μ.real s = 0 ∨ μ.real s = 1 := by
    have hfac : μ.real s * (1 - μ.real s) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases h01 with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ s)
  · right
    have htop : μ s ≠ ⊤ := measure_ne_top μ s
    rw [← ENNReal.ofReal_toReal htop, show (μ s).toReal = 1 from h1, ENNReal.ofReal_one]

end OMA.Proof_mo_500979_R1_H3

theorem OMA.solution : OMA.R_mo_500979_R1.H3 :=
  OMA.Proof_mo_500979_R1_H3.proof_H3
