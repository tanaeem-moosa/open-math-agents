import OMAReductions.R_mo_500979_R1

/-!
Proof of `OMA.R_mo_500979_R1.H2`: transience of 3D Brownian motion on the rational unit grid
`∀ᵐ f ∂μ, ∀ r : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℚ, ¬ ∀ i : Fin 3, |f i (n + min q₊ 1)| ≤ r`.

Strategy:
1. Establish three elementary Gaussian bounds:
   - Symmetry at `0`: `(gaussianReal 0 v).real (Ici 0) ≥ 1/2` and `(Iic 0) ≥ 1/2`.
   - Chernoff tail bound via `mgf_id_gaussianReal` + `integrable_exp_mul_gaussianReal`:
     `(gaussianReal 0 1).real {x | L < |x|} ≤ 2 * exp (-(L^2 / 2))` (`L ≥ 0`), hence
     `≤ 2 * 8! * 2^8 / L^16` via `Real.pow_div_factorial_le_exp`.
   - Small-ball bound via `gaussianPDFReal ≤ 1 / √(2π v)`:
     `(gaussianReal 0 v).real (Icc (-R) R) ≤ 2 * R / √(2π v)`.
2. Prove Lévy's maximal inequality on any finite grid `F ⊆ [0, 1]` using `IsPreBrownianReal.indepFun_shift`
   and symmetry at `0`, then pass to the countable union over `q : ℚ` via `tendsto_measure_iUnion_atTop`:
   `ν.real (∃ q : ℚ, L < |g (n + min q₊ 1) - g n|) ≤ 2 * (gaussianReal 0 1).real {x | L < |x|}`.
3. For each `r : ℕ` and `n ≥ 1`, split `E_n := {∃ q : ℚ, ∀ i, |f i (n + min q₊ 1)| ≤ r}` at
   threshold `L_n = (n : ℝ) ^ (1 / 8 : ℝ)`:
   - either some coordinate has `∃ q, L_n < |f i (n + min q₊ 1) - f i n|` (prob `≤ 3 * C_1 / n^2`),
   - or all 3 independent coordinates satisfy `|f i n| ≤ r + L_n` (prob `≤ C_2(r) / n^(9/8)`).
4. Both series are summable (`Real.summable_one_div_nat_rpow`), so First Borel-Cantelli
   (`ae_eventually_notMem`) + `ae_all_iff` over `r : ℕ` closes `H2`.
-/

namespace OMA.Proof_mo_500979_R1_H2

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

/-! ### Section 1: Elementary Gaussian Bounds -/

private lemma gaussianReal_Ici_ge_half (v : ℝ≥0) :
    (1 / 2 : ℝ) ≤ (gaussianReal 0 v).real (Ici 0) ∧
    (1 / 2 : ℝ) ≤ (gaussianReal 0 v).real (Iic 0) := by
  by_cases hv : v = 0
  · subst hv
    have h1 : (gaussianReal 0 0).real (Ici 0) = 1 := by
      simp [Measure.real, gaussianReal_zero_var]
    have h2 : (gaussianReal 0 0).real (Iic 0) = 1 := by
      simp [Measure.real, gaussianReal_zero_var]
    constructor <;> linarith
  · have hsym : (gaussianReal 0 v) (Ici 0) = (gaussianReal 0 v) (Iic 0) := by
      rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply' _ (Ici 0),
          withDensity_apply' _ (Iic 0)]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
      rw [← hpre]
      have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
      have h1 := hmp.setLIntegral_comp_preimage_emb hemb (gaussianPDF 0 v) (Ici 0)
      rw [hpre] at h1
      rw [← h1, hpre]
      refine setLIntegral_congr_fun (f := fun x : ℝ => gaussianPDF 0 v (-x))
        (g := gaussianPDF 0 v) (measurableSet_Iic (a := (0 : ℝ))) fun x _ => ?_
      simp [gaussianPDF, gaussianPDFReal]
    have hsym_r : (gaussianReal 0 v).real (Ici 0) = (gaussianReal 0 v).real (Iic 0) := by
      simp only [Measure.real, hsym]
    have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by
      ext x; simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]; exact le_total 0 x
    have h1 : (1 : ℝ) ≤ (gaussianReal 0 v).real (Ici 0) + (gaussianReal 0 v).real (Iic 0) := by
      calc (1 : ℝ) = (gaussianReal 0 v).real univ := probReal_univ.symm
        _ = (gaussianReal 0 v).real (Ici 0 ∪ Iic 0) := by rw [hunion]
        _ ≤ (gaussianReal 0 v).real (Ici 0) + (gaussianReal 0 v).real (Iic 0) := measureReal_union_le _ _
    constructor <;> linarith

private lemma gaussianReal_tail_exp {L : ℝ} (hL : 0 ≤ L) :
    (gaussianReal 0 1).real {x : ℝ | L < |x|} ≤ 2 * Real.exp (-(L ^ 2 / 2)) := by
  have hpos_tail : (gaussianReal 0 1).real {x : ℝ | L < x} ≤ Real.exp (-(L ^ 2 / 2)) := by
    let E : Set ℝ := {x : ℝ | L < x}
    have hEm : MeasurableSet E := measurableSet_lt measurable_const measurable_id
    have hint : Integrable (fun x : ℝ => Real.exp (L * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal L
    have hmgf : ∫ x : ℝ, Real.exp (L * x) ∂(gaussianReal 0 1) = Real.exp (L ^ 2 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) L
      simpa [mgf] using h
    have h1 : Real.exp (L ^ 2) * (gaussianReal 0 1).real E ≤ ∫ x in E, Real.exp (L * x) ∂(gaussianReal 0 1) := by
      calc Real.exp (L ^ 2) * (gaussianReal 0 1).real E
          = ∫ _ in E, Real.exp (L ^ 2) ∂(gaussianReal 0 1) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in E, Real.exp (L * x) ∂(gaussianReal 0 1) := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ E))
                hint.integrableOn hEm fun x hx => ?_
              apply Real.exp_le_exp.mpr
              have hlt : L < x := hx
              nlinarith
    have h2 : ∫ x in E, Real.exp (L * x) ∂(gaussianReal 0 1) ≤
        ∫ x : ℝ, Real.exp (L * x) ∂(gaussianReal 0 1) :=
      setIntegral_le_integral hint (ae_of_all _ fun x => (Real.exp_pos _).le)
    rw [hmgf] at h2
    have h3 : Real.exp (L ^ 2) * (gaussianReal 0 1).real E ≤ Real.exp (L ^ 2 / 2) := h1.trans h2
    have h4 : (gaussianReal 0 1).real E ≤ Real.exp (L ^ 2 / 2) / Real.exp (L ^ 2) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr h3
    rw [← Real.exp_sub] at h4
    have heq : L ^ 2 / 2 - L ^ 2 = -(L ^ 2 / 2) := by ring
    rwa [heq] at h4
  have hneg_tail : (gaussianReal 0 1).real {x : ℝ | x < -L} ≤ Real.exp (-(L ^ 2 / 2)) := by
    let E : Set ℝ := {x : ℝ | x < -L}
    have hEm : MeasurableSet E := measurableSet_lt measurable_id measurable_const
    have hint : Integrable (fun x : ℝ => Real.exp ((-L) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (-L)
    have hmgf : ∫ x : ℝ, Real.exp ((-L) * x) ∂(gaussianReal 0 1) = Real.exp (L ^ 2 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-L)
      simpa [mgf] using h
    have h1 : Real.exp (L ^ 2) * (gaussianReal 0 1).real E ≤ ∫ x in E, Real.exp ((-L) * x) ∂(gaussianReal 0 1) := by
      calc Real.exp (L ^ 2) * (gaussianReal 0 1).real E
          = ∫ _ in E, Real.exp (L ^ 2) ∂(gaussianReal 0 1) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in E, Real.exp ((-L) * x) ∂(gaussianReal 0 1) := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ E))
                hint.integrableOn hEm fun x hx => ?_
              apply Real.exp_le_exp.mpr
              have hlt : x < -L := hx
              nlinarith
    have h2 : ∫ x in E, Real.exp ((-L) * x) ∂(gaussianReal 0 1) ≤
        ∫ x : ℝ, Real.exp ((-L) * x) ∂(gaussianReal 0 1) :=
      setIntegral_le_integral hint (ae_of_all _ fun x => (Real.exp_pos _).le)
    rw [hmgf] at h2
    have h3 : Real.exp (L ^ 2) * (gaussianReal 0 1).real E ≤ Real.exp (L ^ 2 / 2) := h1.trans h2
    have h4 : (gaussianReal 0 1).real E ≤ Real.exp (L ^ 2 / 2) / Real.exp (L ^ 2) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr h3
    rw [← Real.exp_sub] at h4
    have heq : L ^ 2 / 2 - L ^ 2 = -(L ^ 2 / 2) := by ring
    rwa [heq] at h4
  have hsub : {x : ℝ | L < |x|} ⊆ {x : ℝ | L < x} ∪ {x : ℝ | x < -L} := by
    intro x hx
    simp only [mem_setOf_eq, lt_abs, mem_union] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc (gaussianReal 0 1).real {x : ℝ | L < |x|}
      ≤ (gaussianReal 0 1).real ({x : ℝ | L < x} ∪ {x : ℝ | x < -L}) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {x : ℝ | L < x} + (gaussianReal 0 1).real {x : ℝ | x < -L} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(L ^ 2 / 2)) := by linarith

private lemma gaussianReal_Icc_le {v : ℝ≥0} (hv : v ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 v).real (Icc (-R) R) ≤ 2 * R / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
  rw [Measure.real, gaussianReal_of_var_ne_zero 0 hv, withDensity_apply' _ (Icc (-R) R)]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 v x ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
    intro x
    rw [gaussianPDF, gaussianPDFReal]
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg (x - 0)]) (by linarith)
    calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / Real.sqrt (2 * Real.pi * (v : ℝ)) := by ring
  have hle : ∫⁻ x in Icc (-R) R, gaussianPDF 0 v x ≤
      ENNReal.ofReal (2 * R / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
    calc ∫⁻ x in Icc (-R) R, gaussianPDF 0 v x
        ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) :=
          setLIntegral_mono' measurableSet_Icc fun x _ => hpdf_le x
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) * volume (Icc (-R) R) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) * ENNReal.ofReal (R - (-R)) := by
          rw [Real.volume_Icc]
      _ = ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi * (v : ℝ))) * (R - (-R))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 * R / Real.sqrt (2 * Real.pi * (v : ℝ))) := by ring_nf
  calc (∫⁻ x in Icc (-R) R, gaussianPDF 0 v x).toReal
      ≤ (ENNReal.ofReal (2 * R / Real.sqrt (2 * Real.pi * (v : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 2 * R / Real.sqrt (2 * Real.pi * (v : ℝ)) :=
        ENNReal.toReal_ofReal (div_nonneg (by linarith) (Real.sqrt_nonneg _))

/-! ### Section 2: Lévy Maximal Inequality on Finite Grids and `ℚ ∩ [0, 1]` -/

private lemma levy_max_sorted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t : ℝ≥0, Measurable (B t))
    {m : ℕ} (ts : Fin m → ℝ≥0) (hmono : Monotone ts) (hle1 : ∀ k : Fin m, ts k ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) :
    P.real (⋃ k : Fin m, {ω | L < |B (ts k) ω|}) ≤ 2 * P.real {ω | L < |B 1 ω|} := by
  let A : Fin m → Set Ω := fun k =>
    {ω | L < |B (ts k) ω| ∧ ∀ j : Fin m, j < k → |B (ts j) ω| ≤ L}
  let Apos : Fin m → Set Ω := fun k =>
    {ω | L < B (ts k) ω ∧ ∀ j : Fin m, j < k → |B (ts j) ω| ≤ L}
  let Aneg : Fin m → Set Ω := fun k =>
    {ω | B (ts k) ω < -L ∧ ∀ j : Fin m, j < k → |B (ts j) ω| ≤ L}
  have hAm : ∀ k : Fin m, MeasurableSet (A k) := fun k => by
    have heq : A k = {ω | L < |B (ts k) ω|} ∩ ⋂ j : Fin m, ⋂ (_ : j < k), {ω | |B (ts j) ω| ≤ L} := by
      ext ω; simp [A]
    rw [heq]
    exact (measurableSet_lt measurable_const (hBm (ts k)).abs).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (hBm (ts j)).abs measurable_const)
  have hApos_m : ∀ k : Fin m, MeasurableSet (Apos k) := fun k => by
    have heq : Apos k = {ω | L < B (ts k) ω} ∩ ⋂ j : Fin m, ⋂ (_ : j < k), {ω | |B (ts j) ω| ≤ L} := by
      ext ω; simp [Apos]
    rw [heq]
    exact (measurableSet_lt measurable_const (hBm (ts k))).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (hBm (ts j)).abs measurable_const)
  have hAneg_m : ∀ k : Fin m, MeasurableSet (Aneg k) := fun k => by
    have heq : Aneg k = {ω | B (ts k) ω < -L} ∩ ⋂ j : Fin m, ⋂ (_ : j < k), {ω | |B (ts j) ω| ≤ L} := by
      ext ω; simp [Aneg]
    rw [heq]
    exact (measurableSet_lt (hBm (ts k)) measurable_const).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (hBm (ts j)).abs measurable_const)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro ω hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · linarith [hj.1, hk.2 j hlt]
    · linarith [hk.1, hj.2 k hgt]
  have hA_union : (⋃ k : Fin m, A k) = ⋃ k : Fin m, {ω | L < |B (ts k) ω|} := by
    ext ω
    simp only [mem_iUnion, A, mem_setOf_eq]
    constructor
    · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
    · rintro ⟨k0, hk0⟩
      classical
      let S : Finset (Fin m) := Finset.univ.filter fun k => L < |B (ts k) ω|
      have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩⟩
      let k := S.min' hSne
      refine ⟨k, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj => ?_⟩
      by_contra hnot
      push_neg at hnot
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
  have hper_k : ∀ k : Fin m, (1 / 2 : ℝ) * P.real (A k) ≤ P.real (A k ∩ {ω | L < |B 1 ω|}) := by
    intro k
    have hsplit : A k = Apos k ∪ Aneg k := by
      ext ω
      simp only [A, Apos, Aneg, mem_union, mem_setOf_eq, lt_abs]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨by linarith, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, h2⟩
        · exact ⟨Or.inr (by linarith), h2⟩
    have hdisj_pn : Disjoint (Apos k) (Aneg k) := by
      rw [Set.disjoint_left]; intro ω h1 h2; linarith [h1.1, h2.1]
    have hA_sum : P.real (A k) = P.real (Apos k) + P.real (Aneg k) := by
      rw [hsplit, measureReal_union hdisj_pn (hAneg_m k)]
    let Dpos : Set Ω := {ω | 0 ≤ B 1 ω - B (ts k) ω}
    let Dneg : Set Ω := {ω | B 1 ω - B (ts k) ω ≤ 0}
    have hind := hB.indepFun_shift (ts k)
    have hD_pre : ∀ S : Set ℝ, MeasurableSet S →
        {ω | B 1 ω - B (ts k) ω ∈ S} =
          (fun ω u => B (ts k + u) ω - B (ts k) ω) ⁻¹' {h : ℝ≥0 → ℝ | h (1 - ts k) ∈ S} := by
      intro S _
      ext ω
      simp only [mem_setOf_eq, mem_preimage, add_tsub_cancel_of_le (hle1 k)]
    have hApos_pre : ∃ E : Set (Set.Iic (ts k) → ℝ), MeasurableSet E ∧
        Apos k = (fun ω (r : Set.Iic (ts k)) => B r ω) ⁻¹' E := by
      refine ⟨{h : Set.Iic (ts k) → ℝ | L < h ⟨ts k, mem_Iic.mpr le_rfl⟩} ∩
          ⋂ j : Fin m, ⋂ (hj : j < k), {h : Set.Iic (ts k) → ℝ | |h ⟨ts j, mem_Iic.mpr (hmono hj.le)⟩| ≤ L}, ?_, ?_⟩
      · exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
          (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
            measurableSet_le (measurable_pi_apply _).abs measurable_const)
      · ext ω; simp [Apos]
    have hAneg_pre : ∃ E : Set (Set.Iic (ts k) → ℝ), MeasurableSet E ∧
        Aneg k = (fun ω (r : Set.Iic (ts k)) => B r ω) ⁻¹' E := by
      refine ⟨{h : Set.Iic (ts k) → ℝ | h ⟨ts k, mem_Iic.mpr le_rfl⟩ < -L} ∩
          ⋂ j : Fin m, ⋂ (hj : j < k), {h : Set.Iic (ts k) → ℝ | |h ⟨ts j, mem_Iic.mpr (hmono hj.le)⟩| ≤ L}, ?_, ?_⟩
      · exact (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
          (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
            measurableSet_le (measurable_pi_apply _).abs measurable_const)
      · ext ω; simp [Aneg]
    obtain ⟨Ep, hEpm, hEp_eq⟩ := hApos_pre
    obtain ⟨En, hEnm, hEn_eq⟩ := hAneg_pre
    have hDpos_m : MeasurableSet {h : ℝ≥0 → ℝ | h (1 - ts k) ∈ Ici (0 : ℝ)} :=
      (measurable_pi_apply (1 - ts k)) measurableSet_Ici
    have hDneg_m : MeasurableSet {h : ℝ≥0 → ℝ | h (1 - ts k) ∈ Iic (0 : ℝ)} :=
      (measurable_pi_apply (1 - ts k)) measurableSet_Iic
    have hind_pos : P.real (Apos k ∩ Dpos) = P.real (Apos k) * P.real Dpos := by
      have hD : Dpos = (fun ω u => B (ts k + u) ω - B (ts k) ω) ⁻¹'
          {h : ℝ≥0 → ℝ | h (1 - ts k) ∈ Ici (0 : ℝ)} := hD_pre (Ici 0) measurableSet_Ici
      rw [inter_comm, hD, hEp_eq]
      simp only [Measure.real, hind.measure_inter_preimage_eq_mul _ _ hDpos_m hEpm, ENNReal.toReal_mul, mul_comm]
    have hind_neg : P.real (Aneg k ∩ Dneg) = P.real (Aneg k) * P.real Dneg := by
      have hD : Dneg = (fun ω u => B (ts k + u) ω - B (ts k) ω) ⁻¹'
          {h : ℝ≥0 → ℝ | h (1 - ts k) ∈ Iic (0 : ℝ)} := hD_pre (Iic 0) measurableSet_Iic
      rw [inter_comm, hD, hEn_eq]
      simp only [Measure.real, hind.measure_inter_preimage_eq_mul _ _ hDneg_m hEnm, ENNReal.toReal_mul, mul_comm]
    have hlawD := hB.hasLaw_sub 1 (ts k)
    have hDpos_ge : (1 / 2 : ℝ) ≤ P.real Dpos := by
      have heq : P.real Dpos = (P.map (B 1 - B (ts k))).real (Ici 0) := by
        simp only [Measure.real, Measure.map_apply_of_aemeasurable hlawD.aemeasurable measurableSet_Ici]
        rfl
      rw [heq, hlawD.map_eq]
      exact (gaussianReal_Ici_ge_half _).1
    have hDneg_ge : (1 / 2 : ℝ) ≤ P.real Dneg := by
      have heq : P.real Dneg = (P.map (B 1 - B (ts k))).real (Iic 0) := by
        simp only [Measure.real, Measure.map_apply_of_aemeasurable hlawD.aemeasurable measurableSet_Iic]
        rfl
      rw [heq, hlawD.map_eq]
      exact (gaussianReal_Ici_ge_half _).2
    have hsub : (Apos k ∩ Dpos) ∪ (Aneg k ∩ Dneg) ⊆ A k ∩ {ω | L < |B 1 ω|} := by
      rintro ω (⟨hp, hd⟩ | ⟨hn, hd⟩)
      · refine ⟨hsplit ▸ Or.inl hp, ?_⟩
        simp only [Dpos, mem_setOf_eq] at hd
        have h1 : L < B 1 ω := by linarith [hp.1]
        exact h1.trans_le (le_abs_self _)
      · refine ⟨hsplit ▸ Or.inr hn, ?_⟩
        simp only [Dneg, mem_setOf_eq] at hd
        have h1 : B 1 ω < -L := by linarith [hn.1]
        have h2 : L < -B 1 ω := by linarith
        exact h2.trans_le (neg_le_abs _)
    have hdisj_u : Disjoint (Apos k ∩ Dpos) (Aneg k ∩ Dneg) :=
      Disjoint.mono inter_subset_left inter_subset_left hdisj_pn
    have hDneg_meas : MeasurableSet Dneg :=
      measurableSet_le ((hBm 1).sub (hBm (ts k))) measurable_const
    have hle_u : P.real (Apos k ∩ Dpos) + P.real (Aneg k ∩ Dneg) ≤ P.real (A k ∩ {ω | L < |B 1 ω|}) := by
      rw [← measureReal_union hdisj_u ((hAneg_m k).inter hDneg_meas)]
      exact measureReal_mono hsub
    have h1 : (1 / 2 : ℝ) * P.real (Apos k) ≤ P.real (Apos k ∩ Dpos) := by
      rw [hind_pos]; nlinarith [measureReal_nonneg (μ := P) (s := Apos k)]
    have h2 : (1 / 2 : ℝ) * P.real (Aneg k) ≤ P.real (Aneg k ∩ Dneg) := by
      rw [hind_neg]; nlinarith [measureReal_nonneg (μ := P) (s := Aneg k)]
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hper_k k
  rw [← Finset.mul_sum] at hsum
  have hL_eq : ∑ k : Fin m, P.real (A k) = P.real (⋃ k : Fin m, {ω | L < |B (ts k) ω|}) := by
    rw [← hA_union, measureReal_iUnion_fintype hA_disj hAm]
  have hR_le : ∑ k : Fin m, P.real (A k ∩ {ω | L < |B 1 ω|}) ≤ P.real {ω | L < |B 1 ω|} := by
    have hdisj_inter : Pairwise (Function.onFun Disjoint fun k : Fin m => A k ∩ {ω | L < |B 1 ω|}) :=
      fun j k hjk => Disjoint.mono inter_subset_left inter_subset_left (hA_disj hjk)
    have hm_inter : ∀ k : Fin m, MeasurableSet (A k ∩ {ω | L < |B 1 ω|}) :=
      fun k => (hAm k).inter (measurableSet_lt measurable_const (hBm 1).abs)
    rw [← measureReal_iUnion_fintype hdisj_inter hm_inter]
    exact measureReal_mono (iUnion_subset fun _ => inter_subset_right)
  linarith

private lemma levy_max_rat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t : ℝ≥0, Measurable (B t)) {L : ℝ} (hL : 0 ≤ L) :
    P.real (⋃ q : ℚ, {ω | L < |B (min (Real.toNNReal (q : ℝ)) 1) ω|}) ≤
      2 * P.real {ω | L < |B 1 ω|} := by
  let u : ℚ → ℝ≥0 := fun q => min (Real.toNNReal (q : ℝ)) 1
  obtain ⟨enum, henum⟩ := exists_surjective_nat ℚ
  let E : ℕ → Set Ω := fun n => ⋃ k ∈ Finset.range n, {ω | L < |B (u (enum k)) ω|}
  have hE_mono : Monotone E := by
    intro m n hmn
    exact biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have hE_union : (⋃ n : ℕ, E n) = ⋃ q : ℚ, {ω | L < |B (u q) ω|} := by
    ext ω
    simp only [E, mem_iUnion, Finset.mem_range, mem_setOf_eq]
    constructor
    · rintro ⟨n, k, _, hk⟩; exact ⟨enum k, hk⟩
    · rintro ⟨q, hq⟩
      obtain ⟨k, rfl⟩ := henum q
      exact ⟨k + 1, k, Nat.lt_succ_self k, hq⟩
  have hE_le : ∀ n : ℕ, P (E n) ≤ ENNReal.ofReal (2 * P.real {ω | L < |B 1 ω|}) := by
    intro n
    classical
    let F : Finset ℝ≥0 := (Finset.range n).image (fun k => u (enum k))
    let l : List ℝ≥0 := F.sort (· ≤ ·)
    let ts : Fin l.length → ℝ≥0 := fun i => l.get i
    have hmono : Monotone ts := by
      intro i j hij
      rcases hij.lt_or_eq with hlt | rfl
      · exact List.pairwise_iff_get.mp (Finset.pairwise_sort F (· ≤ ·)) i j hlt
      · exact le_rfl
    have hle1 : ∀ i : Fin l.length, ts i ≤ 1 := by
      intro i
      have hmem : ts i ∈ F := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l i)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      rw [← hk]
      exact min_le_right _ _
    have hsub : E n ⊆ ⋃ i : Fin l.length, {ω | L < |B (ts i) ω|} := by
      intro ω hω
      simp only [E, mem_iUnion, Finset.mem_range, mem_ofPred_eq] at hω
      obtain ⟨k, hk, hgt⟩ := hω
      have hmem : u (enum k) ∈ l :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      exact mem_iUnion.mpr ⟨i, by change L < |B (l.get i) ω|; rwa [hi]⟩
    have hreal : P.real (E n) ≤ 2 * P.real {ω | L < |B 1 ω|} :=
      (measureReal_mono hsub).trans (levy_max_sorted hB hBm ts hmono hle1 hL)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n))]
    exact ENNReal.ofReal_le_ofReal hreal
  have htend := tendsto_measure_iUnion_atTop (μ := P) hE_mono
  rw [hE_union] at htend
  have hle_enn : P (⋃ q : ℚ, {ω | L < |B (u q) ω|}) ≤
      ENNReal.ofReal (2 * P.real {ω | L < |B 1 ω|}) :=
    le_of_tendsto htend (Eventually.of_forall hE_le)
  calc P.real (⋃ q : ℚ, {ω | L < |B (u q) ω|})
      ≤ (ENNReal.ofReal (2 * P.real {ω | L < |B 1 ω|})).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = 2 * P.real {ω | L < |B 1 ω|} :=
        ENNReal.toReal_ofReal (by positivity)

/-! ### Section 3: 3D Brownian Transience `H2` via Borel-Cantelli -/

theorem proof_H2 : OMA.R_mo_500979_R1.H2 := by
  intro ν hν
  haveI : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  let μ : Measure (Fin 3 → ℝ≥0 → ℝ) := Measure.pi fun _ : Fin 3 => ν
  haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hB : IsPreBrownianReal (fun t (g : ℝ≥0 → ℝ) => g t) ν :=
    ⟨fun I => ⟨(measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable, hν I⟩⟩
  rw [ae_all_iff]
  intro r
  let u : ℚ → ℝ≥0 := fun q => min (Real.toNNReal (q : ℝ)) 1
  let bad : ℕ → Set (Fin 3 → ℝ≥0 → ℝ) := fun n =>
    {f | ∃ q : ℚ, ∀ i : Fin 3, |f i ((n : ℝ≥0) + u q)| ≤ (r : ℝ)}
  suffices hsum : (∑' n : ℕ, μ (bad n)) ≠ ⊤ by
    filter_upwards [ae_eventually_notMem hsum] with f hf
    filter_upwards [hf] with n hn q hq
    exact hn ⟨q, hq⟩
  -- Bound `μ (bad n)` for `n ≥ 1` by `C1 / n^2 + C2 / n^(9/8)`.
  let C1 : ℝ := 12 * (Nat.factorial 8 : ℝ) * (2 : ℝ) ^ 8
  let C2 : ℝ := (2 * ((r : ℝ) + 1) / Real.sqrt (2 * Real.pi)) ^ 3
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hbound : ∀ n : ℕ, 1 ≤ n →
      μ (bad n) ≤ ENNReal.ofReal (C1 / (n : ℝ) ^ 2 + C2 / (n : ℝ) ^ (9 / 8 : ℝ)) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let L : ℝ := (n : ℝ) ^ (1 / 8 : ℝ)
    have hL_ge1 : (1 : ℝ) ≤ L := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hL_pos : 0 < L := by linarith
    -- Split `bad n` into big-increment event `Inc i` (`i : Fin 3`) and small-origin event `Close`.
    let Inc : Fin 3 → Set (Fin 3 → ℝ≥0 → ℝ) := fun i =>
      {f | ∃ q : ℚ, L < |f i ((n : ℝ≥0) + u q) - f i n|}
    let Close : Set (Fin 3 → ℝ≥0 → ℝ) :=
      Set.univ.pi fun _ : Fin 3 => {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L}
    have hsub : bad n ⊆ Close ∪ ⋃ i : Fin 3, Inc i := by
      intro f ⟨q, hq⟩
      by_cases hinc : ∃ i : Fin 3, f ∈ Inc i
      · exact Or.inr (mem_iUnion.mpr hinc)
      · left
        push Not at hinc
        intro i _
        have hnot : ¬ (L < |f i ((n : ℝ≥0) + u q) - f i n|) := by
          intro hgt; exact hinc i ⟨q, hgt⟩
        have hleL : |f i ((n : ℝ≥0) + u q) - f i n| ≤ L := not_lt.mp hnot
        have htri : |f i n| ≤ |f i ((n : ℝ≥0) + u q)| + |f i ((n : ℝ≥0) + u q) - f i n| := by
          have h1 := abs_sub_le (f i n) (f i ((n : ℝ≥0) + u q)) 0
          rw [sub_zero, sub_zero, abs_sub_comm] at h1
          linarith
        change |f i n| ≤ (r : ℝ) + L
        linarith [hq i]
    -- Bound each `μ.real (Inc i) ≤ 4 * exp(-(L^2/2)) ≤ (C1/3) / n^2`.
    have hInc_le : ∀ i : Fin 3, μ.real (Inc i) ≤ (C1 / 3) / (n : ℝ) ^ 2 := by
      intro i
      let Inc1 : Set (ℝ≥0 → ℝ) := ⋃ q : ℚ, {g | L < |g ((n : ℝ≥0) + u q) - g n|}
      have hInc_eq : Inc i = (Function.eval i) ⁻¹' Inc1 := by
        ext f; simp [Inc, Inc1]
      have hInc1_m : MeasurableSet Inc1 :=
        MeasurableSet.iUnion fun q =>
          measurableSet_lt measurable_const ((measurable_pi_apply ((n : ℝ≥0) + u q)).sub (measurable_pi_apply (n : ℝ≥0))).abs
      have hmp_eval : MeasurePreserving (Function.eval i) μ ν :=
        measurePreserving_eval (fun _ : Fin 3 => ν) i
      have hreal_eq : μ.real (Inc i) = ν.real Inc1 := by
        rw [hInc_eq]
        simp only [Measure.real, hmp_eval.measure_preimage hInc1_m.nullMeasurableSet]
      rw [hreal_eq]
      have hshift : IsPreBrownianReal (fun t (g : ℝ≥0 → ℝ) => g ((n : ℝ≥0) + t) - g n) ν :=
        hB.shift n
      have hshift_m : ∀ t : ℝ≥0, Measurable (fun g : ℝ≥0 → ℝ => g ((n : ℝ≥0) + t) - g n) :=
        fun t => (measurable_pi_apply ((n : ℝ≥0) + t)).sub (measurable_pi_apply (n : ℝ≥0))
      have hlevy := levy_max_rat hshift hshift_m hL_pos.le
      have hlaw1 : ν.real {g : ℝ≥0 → ℝ | L < |g ((n : ℝ≥0) + 1) - g n|} =
          (gaussianReal 0 1).real {x : ℝ | L < |x|} := by
        have hlaw := hshift.hasLaw_eval 1
        have hm : MeasurableSet {x : ℝ | L < |x|} := measurableSet_lt measurable_const measurable_id.abs
        simp only [Measure.real]
        rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
        rfl
      rw [hlaw1] at hlevy
      have htail := gaussianReal_tail_exp hL_pos.le
      have hfac : (L ^ 2 / 2) ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp (L ^ 2 / 2) :=
        Real.pow_div_factorial_le_exp (x := L ^ 2 / 2) (by positivity) 8
      have hexp_le : Real.exp (-(L ^ 2 / 2)) ≤ (Nat.factorial 8 : ℝ) * (2 : ℝ) ^ 8 / (n : ℝ) ^ 2 := by
        have hL16 : L ^ 16 = (n : ℝ) ^ 2 := by
          dsimp only [L]
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 16, ← Real.rpow_mul hn_pos.le]
          norm_num
        have hpow_eq : (L ^ 2 / 2) ^ 8 = (n : ℝ) ^ 2 / (2 : ℝ) ^ 8 := by
          rw [div_pow, ← pow_mul, hL16]
        rw [hpow_eq] at hfac
        rw [Real.exp_neg]
        have hpos_lhs : 0 < (n : ℝ) ^ 2 / (2 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ) := by positivity
        have hinv := inv_anti₀ hpos_lhs hfac
        calc (Real.exp (L ^ 2 / 2))⁻¹
            ≤ ((n : ℝ) ^ 2 / (2 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ))⁻¹ := hinv
          _ = (Nat.factorial 8 : ℝ) * (2 : ℝ) ^ 8 / (n : ℝ) ^ 2 := by field_simp
      have hC1_eq : (C1 / 3) / (n : ℝ) ^ 2 = 4 * ((Nat.factorial 8 : ℝ) * (2 : ℝ) ^ 8 / (n : ℝ) ^ 2) := by
        dsimp only [C1]; ring
      rw [hC1_eq]
      linarith
    -- Bound `μ.real Close ≤ C2 / n^(9/8)`.
    have hClose_le : μ.real Close ≤ C2 / (n : ℝ) ^ (9 / 8 : ℝ) := by
      have hpi : μ.real Close = (ν.real {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L}) ^ 3 := by
        simp only [Measure.real, Close, μ, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ENNReal.toReal_pow]
      rw [hpi]
      have h1d : ν.real {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L} ≤
          2 * ((r : ℝ) + 1) / Real.sqrt (2 * Real.pi) / (n : ℝ) ^ (3 / 8 : ℝ) := by
        have hlaw := hB.hasLaw_eval n
        have hset : {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L} =
            (fun g : ℝ≥0 → ℝ => g n) ⁻¹' Icc (-((r : ℝ) + L)) ((r : ℝ) + L) := by
          ext g; simp [abs_le]
        have hlaw_eq : ν.real {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L} =
            (gaussianReal 0 n).real (Icc (-((r : ℝ) + L)) ((r : ℝ) + L)) := by
          rw [hset]
          simp only [Measure.real]
          rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc]
        rw [hlaw_eq]
        have hn_ne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hIcc := gaussianReal_Icc_le hn_ne (by positivity : 0 ≤ (r : ℝ) + L)
        have hnum : (r : ℝ) + L ≤ ((r : ℝ) + 1) * L := by
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          nlinarith
        have hsqrt_eq : Real.sqrt (2 * Real.pi * ((n : ℝ≥0) : ℝ)) =
            Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [NNReal.coe_natCast, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (n : ℝ)]
        have hpow_div : L / (n : ℝ) ^ (1 / 2 : ℝ) = 1 / (n : ℝ) ^ (3 / 8 : ℝ) := by
          dsimp only [L]
          rw [div_eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne' (Real.rpow_pos_of_pos hn_pos _).ne',
              one_mul, ← Real.rpow_add hn_pos]
          norm_num
        calc (gaussianReal 0 n).real (Icc (-((r : ℝ) + L)) ((r : ℝ) + L))
            ≤ 2 * ((r : ℝ) + L) / Real.sqrt (2 * Real.pi * ((n : ℝ≥0) : ℝ)) := hIcc
          _ ≤ 2 * (((r : ℝ) + 1) * L) / Real.sqrt (2 * Real.pi * ((n : ℝ≥0) : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          _ = (2 * ((r : ℝ) + 1) / Real.sqrt (2 * Real.pi)) * (L / (n : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [hsqrt_eq]; ring
          _ = 2 * ((r : ℝ) + 1) / Real.sqrt (2 * Real.pi) / (n : ℝ) ^ (3 / 8 : ℝ) := by
              rw [hpow_div]; ring
      have hnn : 0 ≤ ν.real {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L} := measureReal_nonneg
      calc (ν.real {g : ℝ≥0 → ℝ | |g n| ≤ (r : ℝ) + L}) ^ 3
          ≤ (2 * ((r : ℝ) + 1) / Real.sqrt (2 * Real.pi) / (n : ℝ) ^ (3 / 8 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ hnn h1d 3
        _ = C2 / (n : ℝ) ^ (9 / 8 : ℝ) := by
            dsimp only [C2]
            rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 8 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
            norm_num
    -- Combine union bound!
    have htot_real : μ.real (bad n) ≤ C1 / (n : ℝ) ^ 2 + C2 / (n : ℝ) ^ (9 / 8 : ℝ) := by
      have h1 : μ.real (bad n) ≤ μ.real Close + μ.real (⋃ i : Fin 3, Inc i) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have h2 : μ.real (⋃ i : Fin 3, Inc i) ≤ ∑ i : Fin 3, μ.real (Inc i) :=
        measureReal_iUnion_fintype_le Inc
      have h3 : ∑ i : Fin 3, μ.real (Inc i) ≤ ∑ _ : Fin 3, (C1 / 3) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => hInc_le i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (3 : ℝ) * ((C1 / 3) / (n : ℝ) ^ 2) = C1 / (n : ℝ) ^ 2 := by ring
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad n))]
    exact ENNReal.ofReal_le_ofReal htot_real
  -- Show `∑' n, μ (bad n) < ⊤` using summability of `1 / n^2` and `1 / n^(9/8)`.
  have hsum1 : Summable (fun n : ℕ => C1 / (n : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    simpa [div_eq_mul_inv] using h.mul_left C1
  have hsum2 : Summable (fun n : ℕ => C2 / (n : ℝ) ^ (9 / 8 : ℝ)) := by
    have h := (Real.summable_one_div_nat_rpow (p := (9 / 8 : ℝ))).mpr (by norm_num)
    simpa [div_eq_mul_inv] using h.mul_left C2
  let boundFn : ℕ → ℝ := fun n => if n = 0 then 1 else C1 / (n : ℝ) ^ 2 + C2 / (n : ℝ) ^ (9 / 8 : ℝ)
  have hbound_sum : Summable boundFn := by
    have hadd := hsum1.add hsum2
    refine (summable_nat_add_iff 1).mp ?_
    have heq : (fun n : ℕ => boundFn (n + 1)) =
        fun n : ℕ => C1 / ((n + 1 : ℕ) : ℝ) ^ 2 + C2 / ((n + 1 : ℕ) : ℝ) ^ (9 / 8 : ℝ) := by
      funext n; simp [boundFn]
    rw [heq]
    exact (summable_nat_add_iff 1).mpr hadd
  have hle_all : ∀ n : ℕ, μ (bad n) ≤ ENNReal.ofReal (boundFn n) := by
    intro n
    by_cases h0 : n = 0
    · subst h0
      simp only [boundFn, ↓reduceIte, ENNReal.ofReal_one]
      exact prob_le_one
    · simp only [boundFn, h0, ↓reduceIte]
      exact hbound n (Nat.one_le_iff_ne_zero.mpr h0)
  have hlt_top : (∑' n : ℕ, μ (bad n)) < ⊤ := by
    calc (∑' n : ℕ, μ (bad n))
        ≤ ∑' n : ℕ, ENNReal.ofReal (boundFn n) := ENNReal.tsum_le_tsum hle_all
      _ = ENNReal.ofReal (∑' n : ℕ, boundFn n) := (ENNReal.ofReal_tsum_of_nonneg
            (fun n => by dsimp only [boundFn]; split_ifs <;> positivity) hbound_sum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact hlt_top.ne

end OMA.Proof_mo_500979_R1_H2

theorem OMA.solution : OMA.R_mo_500979_R1.H2 :=
  OMA.Proof_mo_500979_R1_H2.proof_H2
