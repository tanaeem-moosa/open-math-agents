import OMAReductions.R_mo_265431_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Step mo-265431.R1.H4.R1.H3.R1.H1.R1.H1: centroid-shift vs volume-loss Lipschitz bound
-- Credit: @tanaeem-moosa

open OMA.S_mo_265431 MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro S S' M hM hKS hKS' hsub hball hV'_pos
  have hS_meas : MeasurableSet S := hKS.measurableSet
  have hS'_meas : MeasurableSet S' := hKS'.measurableSet
  have hD_meas : MeasurableSet (S \ S') := hS_meas.diff hS'_meas
  have hS_fin : volume S < ∞ := hKS.measure_lt_top
  have hS'_fin : volume S' < ∞ := hKS'.measure_lt_top
  have hD_fin : volume (S \ S') < ∞ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hS_fin
  have hS_pos : 0 < volume S := lt_of_lt_of_le hV'_pos (measure_mono hsub)
  set V : ℝ := (volume S).toReal
  set V' : ℝ := (volume S').toReal
  have hV'_pos_r : 0 < V' := ENNReal.toReal_pos hV'_pos.ne' hS'_fin.ne
  have hV_pos_r : 0 < V := ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
  have hV'_le_V : V' ≤ V := ENNReal.toReal_mono hS_fin.ne (measure_mono hsub)
  have hVD_eq : (volume (S \ S')).toReal = V - V' := by
    rw [measure_sdiff hsub hS'_meas.nullMeasurableSet hS'_fin.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub) hS_fin.ne]
  have hInt_S : IntegrableOn (fun z : ℂ => z) S volume :=
    continuous_id.continuousOn.integrableOn_compact hKS
  have hInt_S' : IntegrableOn (fun z : ℂ => z) S' volume := hInt_S.mono_set hsub
  have hInt_D : IntegrableOn (fun z : ℂ => z) (S \ S') volume := hInt_S.mono_set Set.sdiff_subset
  have hbound_int : ∀ A : Set ℂ, MeasurableSet A → A ⊆ Metric.closedBall (0 : ℂ) M →
      volume A < ∞ → IntegrableOn (fun z : ℂ => z) A volume →
      ‖∫ z in A, z ∂volume‖ ≤ M * (volume A).toReal := by
    intro A hA_meas hA_sub hA_fin hIntA
    have : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hA_fin⟩
    have h1 : ‖∫ z in A, z ∂volume‖ ≤ ∫ z in A, ‖z‖ ∂volume :=
      norm_integral_le_integral_norm _
    have h2 : ∫ z in A, ‖z‖ ∂volume ≤ ∫ _ in A, M ∂volume := by
      apply integral_mono_ae hIntA.norm (integrable_const M)
      change ∀ᵐ z ∂volume.restrict A, ‖z‖ ≤ M
      rw [ae_restrict_iff' hA_meas]
      exact Filter.Eventually.of_forall fun z hz => by
        have hmem := hA_sub hz
        rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have h3 : ∫ _ in A, M ∂volume = M * (volume A).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    linarith
  have hInt_S_norm : ‖∫ z in S, z ∂volume‖ ≤ M * V :=
    hbound_int S hS_meas hball hS_fin hInt_S
  have hInt_D_norm : ‖∫ z in S \ S', z ∂volume‖ ≤ M * (V - V') := by
    rw [← hVD_eq]
    exact hbound_int (S \ S') hD_meas (Set.sdiff_subset.trans hball) hD_fin hInt_D
  have hcent_S_norm : ‖centroid S‖ ≤ M := by
    unfold centroid
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hV_pos_r]
    have h1 : V⁻¹ * ‖∫ z in S, z ∂volume‖ ≤ V⁻¹ * (M * V) :=
      mul_le_mul_of_nonneg_left hInt_S_norm (inv_nonneg.mpr (le_of_lt hV_pos_r))
    have h2 : V⁻¹ * (M * V) = M := by field_simp [ne_of_gt hV_pos_r]
    linarith
  have hsplit : ∫ z in S, z ∂volume = (∫ z in S', z ∂volume) + ∫ z in S \ S', z ∂volume := by
    have hunion := setIntegral_union disjoint_sdiff_self_right hD_meas hInt_S' hInt_D
    rwa [Set.union_sdiff_cancel hsub] at hunion
  have hVS : V • centroid S = ∫ z in S, z ∂volume := by
    unfold centroid
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hV_pos_r), one_smul]
  have hVS' : V' • centroid S' = ∫ z in S', z ∂volume := by
    unfold centroid
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hV'_pos_r), one_smul]
  have hdiff_id : V' • (centroid S' - centroid S) =
      (V - V') • centroid S - ∫ z in S \ S', z ∂volume := by
    rw [smul_sub, hVS', sub_smul, hVS, hsplit]
    abel
  have hnorm_lhs : ‖V' • (centroid S' - centroid S)‖ = V' * ‖centroid S' - centroid S‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hV'_pos_r]
  have hnorm_rhs : ‖(V - V') • centroid S - ∫ z in S \ S', z ∂volume‖ ≤ 2 * M * (V - V') := by
    calc ‖(V - V') • centroid S - ∫ z in S \ S', z ∂volume‖
        ≤ ‖(V - V') • centroid S‖ + ‖∫ z in S \ S', z ∂volume‖ := norm_sub_le _ _
      _ = (V - V') * ‖centroid S‖ + ‖∫ z in S \ S', z ∂volume‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ (V - V') * M + M * (V - V') :=
        add_le_add (mul_le_mul_of_nonneg_left hcent_S_norm (by linarith)) hInt_D_norm
      _ = 2 * M * (V - V') := by ring
  have hmul_le : V' * ‖centroid S' - centroid S‖ ≤ 2 * M * (V - V') := by
    rw [← hnorm_lhs, hdiff_id]
    exact hnorm_rhs
  have hrhs_eq : (2 * M / V') * (V - V') = (2 * M * (V - V')) / V' := by ring
  rw [hrhs_eq, le_div_iff₀ hV'_pos_r]
  linarith
