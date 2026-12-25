import OMAReductions.R_mo_196319_R1_H4_R1
import Mathlib

-- Step mo-196319.R1.H4.R1.H2: hypothesis H2 of reduction mo-196319.R1.H4.R1
-- Credit: @tanaeem-moosa

open scoped RealInnerProductSpace

private lemma norm_sum_unit_simplex_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (hnorm : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = (1 : ℝ) / 2)
    (c : ι → ℝ) :
    ‖∑ i, c i • v i‖ ^ 2 = (1 / 2 : ℝ) * ∑ i, (c i) ^ 2 + (1 / 2 : ℝ) * (∑ i, c i) ^ 2 := by
  have hvv : ∀ i, ⟪v i, v i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hnorm i, one_pow]
  have hexp :
      ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp]
  have hsplit : ∀ i : ι,
      ∑ j, c i * c j * ⟪v i, v j⟫ =
        (1 / 2 : ℝ) * (c i) ^ 2 + (1 / 2 : ℝ) * (c i * ∑ j, c j) := by
    intro i
    have hdiag :
        ∑ j, c i * c j * ⟪v i, v j⟫ =
          ∑ j, (c i * c j * (1 / 2 : ℝ) + if j = i then (1 / 2 : ℝ) * (c i) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        rw [hvv j, if_pos rfl]
        ring
      · rw [hinner i j (Ne.symm hji), if_neg hji]
        ring
    rw [hdiag, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    have hfac : ∑ j, c i * c j * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (c i * ∑ j, c j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfac]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1.H2 := by
  intro K hK
  by_cases hne : K.Nonempty
  · classical
    obtain ⟨x0, hx0⟩ := hne
    let S : Finset (OMA.S_mo_196319.Space 9) := K.erase x0
    let v : S → OMA.S_mo_196319.Space 9 := fun a => a.1 - x0
    have hv_norm : ∀ a : S, ‖v a‖ = 1 := by
      intro a
      have haK : a.1 ∈ K := Finset.mem_of_mem_erase a.2
      have hane : a.1 ≠ x0 := Finset.ne_of_mem_erase a.2
      simpa [v, dist_eq_norm] using hK a.1 haK x0 hx0 hane
    have hv_inner : ∀ a b : S, a ≠ b → ⟪v a, v b⟫ = (1 : ℝ) / 2 := by
      intro a b hab
      have haK : a.1 ∈ K := Finset.mem_of_mem_erase a.2
      have hbK : b.1 ∈ K := Finset.mem_of_mem_erase b.2
      have hne' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hdist : ‖v a - v b‖ = 1 := by
        have hsub : v a - v b = a.1 - b.1 := by simp only [v]; abel
        rw [hsub, ← dist_eq_norm]
        exact hK a.1 haK b.1 hbK hne'
      have hsq : ‖v a - v b‖ ^ 2 = ‖v a‖ ^ 2 - 2 * ⟪v a, v b⟫ + ‖v b‖ ^ 2 := by
        rw [norm_sub_sq_real]
      rw [hdist, hv_norm a, hv_norm b] at hsq
      linarith
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : ‖∑ a : S, c a • v a‖ ^ 2 = 0 := by rw [hc, norm_zero, zero_pow two_ne_zero]
      rw [norm_sum_unit_simplex_eq v hv_norm hv_inner c] at h0
      have hsq_nonneg : 0 ≤ ∑ a : S, (c a) ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg (c a)
      have hsum_nonneg : 0 ≤ (∑ a : S, c a) ^ 2 := sq_nonneg _
      have hsq_zero : ∑ a : S, (c a) ^ 2 = 0 := by linarith
      intro a
      have ha0 : (c a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (c b)).mp hsq_zero a (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp ha0
    have hcard_le : Fintype.card S ≤ Module.finrank ℝ (OMA.S_mo_196319.Space 9) :=
      hli.fintype_card_le_finrank
    have hrank : Module.finrank ℝ (OMA.S_mo_196319.Space 9) = 9 := by
      simpa [OMA.S_mo_196319.Space] using
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 9))
    have hScard : Fintype.card S = K.card - 1 := by
      rw [Fintype.card_coe]
      exact Finset.card_erase_of_mem hx0
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega
