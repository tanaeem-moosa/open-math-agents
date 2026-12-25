import OMAReductions.R_mo_196319_R1_H4_R1
import Mathlib

-- Step mo-196319.R1.H4.R1.H1: hypothesis H1 of reduction mo-196319.R1.H4.R1
-- Credit: @tanaeem-moosa

open scoped RealInnerProductSpace

private lemma continuous_sup'_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset E) (hF : F.Nonempty) :
    Continuous (fun q : E => F.sup' hF (fun x => ‖x - q‖ ^ 2)) := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact (continuous_const.sub continuous_id).norm.pow 2
  | cons a s ha hs ih =>
    have hcons :
        (fun q : E => (s.cons a ha).sup' (Finset.cons_nonempty ha) (fun x => ‖x - q‖ ^ 2)) =
          fun q => max (‖a - q‖ ^ 2) (s.sup' hs (fun x => ‖x - q‖ ^ 2)) := by
      funext q
      exact Finset.sup'_cons hs (fun x => ‖x - q‖ ^ 2)
    rw [hcons]
    exact ((continuous_const.sub continuous_id).norm.pow 2).max ih

private lemma exists_global_min_radius_sq
    (F : Finset (OMA.S_mo_196319.Space 9)) (hF : F.Nonempty)
    (hdiam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1) :
    ∃ p : OMA.S_mo_196319.Space 9,
      ∀ q : OMA.S_mo_196319.Space 9,
        F.sup' hF (fun x => ‖x - p‖ ^ 2) ≤ F.sup' hF (fun x => ‖x - q‖ ^ 2) := by
  have ⟨x0, hx0⟩ := hF
  let f : OMA.S_mo_196319.Space 9 → ℝ := fun q => F.sup' hF (fun x => ‖x - q‖ ^ 2)
  have hf_cont : Continuous f := continuous_sup'_sq F hF
  have hB_comp : IsCompact (Metric.closedBall x0 (2 : ℝ)) := isCompact_closedBall x0 2
  have hB_ne : (Metric.closedBall x0 (2 : ℝ)).Nonempty :=
    ⟨x0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨p, hpB, hpmin⟩ := hB_comp.exists_isMinOn hB_ne hf_cont.continuousOn
  refine ⟨p, fun q => ?_⟩
  by_cases hqB : q ∈ Metric.closedBall x0 (2 : ℝ)
  · exact hpmin hqB
  · have hgt : (2 : ℝ) < dist q x0 := by
      simpa [Metric.mem_closedBall, not_le] using hqB
    have hfx0 : f x0 ≤ 1 := by
      refine Finset.sup'_le hF _ fun x hx => ?_
      have h1 : ‖x - x0‖ ≤ 1 := by simpa [dist_eq_norm] using hdiam x hx x0 hx0
      have h0 : 0 ≤ ‖x - x0‖ := norm_nonneg _
      nlinarith
    have hfp : f p ≤ 1 := (hpmin (Metric.mem_closedBall_self (by norm_num))).trans hfx0
    have hfq : 4 < f q := by
      have hle : ‖x0 - q‖ ^ 2 ≤ f q := Finset.le_sup' (fun x => ‖x - q‖ ^ 2) hx0
      have hnorm : (2 : ℝ) < ‖x0 - q‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact hgt
      nlinarith
    linarith

private lemma mem_convexHull_active
    (F : Finset (OMA.S_mo_196319.Space 9)) (hF : F.Nonempty)
    (p : OMA.S_mo_196319.Space 9)
    (hmin : ∀ q : OMA.S_mo_196319.Space 9,
      F.sup' hF (fun x => ‖x - p‖ ^ 2) ≤ F.sup' hF (fun x => ‖x - q‖ ^ 2)) :
    p ∈ convexHull ℝ
      ((F.filter (fun x => ‖x - p‖ ^ 2 = F.sup' hF (fun y => ‖y - p‖ ^ 2)) : Finset _) :
        Set (OMA.S_mo_196319.Space 9)) := by
  classical
  set R2 : ℝ := F.sup' hF (fun y => ‖y - p‖ ^ 2)
  set A : Finset (OMA.S_mo_196319.Space 9) := F.filter (fun x => ‖x - p‖ ^ 2 = R2)
  have hA_ne : A.Nonempty := by
    obtain ⟨x, hxF, hxR⟩ := Finset.exists_mem_eq_sup' hF (fun y => ‖y - p‖ ^ 2)
    exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxR.symm⟩⟩
  by_contra hp_not
  set K : Set (OMA.S_mo_196319.Space 9) := convexHull ℝ (A : Set (OMA.S_mo_196319.Space 9))
  have hK_comp : IsCompact K := A.finite_toSet.isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_ne : K.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    exact ⟨a, subset_convexHull ℝ _ ha⟩
  have hcont : Continuous (fun z : OMA.S_mo_196319.Space 9 => ‖z - p‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  obtain ⟨q, hqK, hqmin⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  set d : OMA.S_mo_196319.Space 9 := q - p
  have hd_ne : d ≠ 0 := by
    intro h0
    have hqp : q = p := sub_eq_zero.mp h0
    exact hp_not (hqp ▸ hqK)
  have hd_pos : 0 < ‖d‖ ^ 2 := by positivity
  have hinner_ge : ∀ a ∈ A, ‖d‖ ^ 2 ≤ ⟪a - p, d⟫ := by
    intro a ha
    have haK : a ∈ K := subset_convexHull ℝ _ ha
    have hproj : 0 ≤ ⟪a - q, d⟫ := by
      by_contra hlt
      have hneg : ⟪a - q, d⟫ < 0 := not_le.mp hlt
      set t : ℝ := min 1 ((-⟪a - q, d⟫) / (‖a - q‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ (-⟪a - q, d⟫) / (‖a - q‖ ^ 2 + 1) := min_le_right _ _
      have hzK : (1 - t) • q + t • a ∈ K := hK_conv hqK haK (by linarith) ht_pos.le (by ring)
      have hz_sub : ((1 - t) • q + t • a) - p = d + t • (a - q) := by
        simp only [d]
        module
      have hle_min : ‖d‖ ^ 2 ≤ ‖d + t • (a - q)‖ ^ 2 := by
        simpa [hz_sub, d] using hqmin hzK
      have hexp : ‖d + t • (a - q)‖ ^ 2 = ‖d‖ ^ 2 + 2 * t * ⟪d, a - q⟫ + t ^ 2 * ‖a - q‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        ring
      rw [hexp, real_inner_comm] at hle_min
      have hdiv : 2 * ⟪a - q, d⟫ + t * ‖a - q‖ ^ 2 ≥ 0 := by nlinarith
      have hmul : t * (‖a - q‖ ^ 2 + 1) ≤ -⟪a - q, d⟫ := by
        have hden : (0 : ℝ) < ‖a - q‖ ^ 2 + 1 := by positivity
        exact (le_div_iff₀ hden).mp ht_le2
      nlinarith
    have hsplit : a - p = (a - q) + d := by simp only [d]; abel
    rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  set B : Finset (OMA.S_mo_196319.Space 9) := F.filter (fun x => ‖x - p‖ ^ 2 ≠ R2)
  have hB_lt : ∀ x ∈ B, ‖x - p‖ ^ 2 < R2 := by
    intro x hx
    have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
    have hxne : ‖x - p‖ ^ 2 ≠ R2 := (Finset.mem_filter.mp hx).2
    exact lt_of_le_of_ne (Finset.le_sup' (fun y => ‖y - p‖ ^ 2) hxF) hxne
  have heps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ x ∈ B, ‖x - (p + ε • d)‖ ^ 2 < R2 := by
    by_cases hBne : B.Nonempty
    · set δ : ℝ := B.inf' hBne (fun x => R2 - ‖x - p‖ ^ 2)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro x hx
        linarith [hB_lt x hx]
      set M : ℝ := B.sup' hBne (fun x => 2 * ‖x - p‖ * ‖d‖ + ‖d‖ ^ 2)
      have hM_nonneg : 0 ≤ M := by
        obtain ⟨x, hx⟩ := hBne
        exact le_trans (by positivity) (Finset.le_sup' (fun y => 2 * ‖y - p‖ * ‖d‖ + ‖d‖ ^ 2) hx)
      refine ⟨min (1 / 2) (δ / (2 * M + 2)), ?_, ?_, ?_⟩
      · exact lt_min (by norm_num) (div_pos hδ_pos (by linarith))
      · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      · intro x hx
        set ε : ℝ := min (1 / 2) (δ / (2 * M + 2))
        have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
        have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hε_le2 : ε ≤ δ / (2 * M + 2) := min_le_right _ _
        have hsub : x - (p + ε • d) = (x - p) - ε • d := by abel
        rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hε_pos.le]
        have hcs : -⟪x - p, d⟫ ≤ ‖x - p‖ * ‖d‖ := by
          linarith [(abs_le.mp (abs_real_inner_le_norm (x - p) d)).1]
        have hMx : 2 * ‖x - p‖ * ‖d‖ + ‖d‖ ^ 2 ≤ M :=
          Finset.le_sup' (fun y => 2 * ‖y - p‖ * ‖d‖ + ‖d‖ ^ 2) hx
        have hδx : δ ≤ R2 - ‖x - p‖ ^ 2 :=
          Finset.inf'_le (fun y => R2 - ‖y - p‖ ^ 2) hx
        have hεM : ε * (2 * M + 2) ≤ δ := (le_div_iff₀ (by linarith)).mp hε_le2
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        nlinarith [norm_nonneg (x - p), norm_nonneg d]
    · exact ⟨1 / 2, by norm_num, by norm_num, fun x hx => False.elim (hBne ⟨x, hx⟩)⟩
  obtain ⟨ε, hε_pos, hε_lt1, hB_ok⟩ := heps
  have hstrict : F.sup' hF (fun x => ‖x - (p + ε • d)‖ ^ 2) < R2 := by
    rw [Finset.sup'_lt_iff]
    intro x hxF
    by_cases hxA : ‖x - p‖ ^ 2 = R2
    · have hmemA : x ∈ A := Finset.mem_filter.mpr ⟨hxF, hxA⟩
      have hsub : x - (p + ε • d) = (x - p) - ε • d := by abel
      rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hε_pos.le, hxA]
      have hge := hinner_ge x hmemA
      have h1 : ε * ‖d‖ ^ 2 ≤ ε * ⟪x - p, d⟫ := mul_le_mul_of_nonneg_left hge hε_pos.le
      have h2 : ε ^ 2 * ‖d‖ ^ 2 < 2 * (ε * ‖d‖ ^ 2) := by
        nlinarith [mul_pos hε_pos hd_pos]
      have h3 : (ε * ‖d‖) ^ 2 = ε ^ 2 * ‖d‖ ^ 2 := by ring
      linarith
    · exact hB_ok x (Finset.mem_filter.mpr ⟨hxF, hxA⟩)
  linarith [hmin (p + ε • d)]

private lemma jung_bound_of_mem_convexHull
    (F : Finset (OMA.S_mo_196319.Space 9)) (hF : F.Nonempty)
    (hdiam : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ 1)
    (p : OMA.S_mo_196319.Space 9)
    (hp : p ∈ convexHull ℝ
      ((F.filter (fun x => ‖x - p‖ ^ 2 = F.sup' hF (fun y => ‖y - p‖ ^ 2)) : Finset _) :
        Set (OMA.S_mo_196319.Space 9))) :
    F.sup' hF (fun y => ‖y - p‖ ^ 2) ≤ (9 : ℝ) / 20 := by
  classical
  set R2 : ℝ := F.sup' hF (fun y => ‖y - p‖ ^ 2)
  obtain ⟨ι, hfin, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp
  let : Fintype ι := hfin
  have hz_mem : ∀ i : ι, z i ∈ F ∧ ‖z i - p‖ ^ 2 = R2 := by
    intro i
    have hmem := hz_sub ⟨i, rfl⟩
    exact Finset.mem_filter.mp hmem
  have hsum_zero : ∑ i : ι, w i • (z i - p) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, hw_comb, ← Finset.sum_smul, hw_sum, one_smul, sub_self]
  have hlhs_eq :
      ∑ i : ι, ∑ j : ι, w i * w j * ‖z i - z j‖ ^ 2 = 2 * R2 := by
    have hterm : ∀ i j : ι,
        w i * w j * ‖z i - z j‖ ^ 2 =
          w i * w j * R2 + w i * w j * R2 - 2 * ⟪w i • (z i - p), w j • (z j - p)⟫ := by
      intro i j
      have hsub : z i - z j = (z i - p) - (z j - p) := by abel
      rw [hsub, norm_sub_sq_real, (hz_mem i).2, (hz_mem j).2,
        real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hterm]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : ι, ∑ j : ι, w i * w j * R2 = R2 := by
      have : ∀ i : ι, ∑ j : ι, w i * w j * R2 = w i * R2 * ∑ j : ι, w j := fun i => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [this, hw_sum, mul_one, ← Finset.sum_mul, hw_sum, one_mul]
    have h2 : ∑ i : ι, ∑ j : ι, (2 : ℝ) * ⟪w i • (z i - p), w j • (z j - p)⟫ = 0 := by
      have hinner0 :
          ∑ i : ι, ∑ j : ι, ⟪w i • (z i - p), w j • (z j - p)⟫ = 0 := by
        have : ∑ i : ι, ∑ j : ι, ⟪w i • (z i - p), w j • (z j - p)⟫ =
            ⟪∑ i : ι, w i • (z i - p), ∑ j : ι, w j • (z j - p)⟫ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
        rw [this, hsum_zero, inner_zero_left]
      calc
        ∑ i : ι, ∑ j : ι, (2 : ℝ) * ⟪w i • (z i - p), w j • (z j - p)⟫
            = ∑ i : ι, (2 : ℝ) * ∑ j : ι, ⟪w i • (z i - p), w j • (z j - p)⟫ := by
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        _ = (2 : ℝ) * ∑ i : ι, ∑ j : ι, ⟪w i • (z i - p), w j • (z j - p)⟫ := by
              rw [← Finset.mul_sum]
        _ = 0 := by rw [hinner0, mul_zero]
    rw [h1, h2]
    ring
  have hlhs_le :
      ∑ i : ι, ∑ j : ι, w i * w j * ‖z i - z j‖ ^ 2 ≤ 1 - ∑ i : ι, (w i) ^ 2 := by
    have hle_ite :
        ∑ i : ι, ∑ j : ι, w i * w j * ‖z i - z j‖ ^ 2 ≤
          ∑ i : ι, ∑ j : ι, (w i * w j - if j = i then (w i) ^ 2 else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, if_pos rfl]
        ring_nf
        exact le_rfl
      · rw [if_neg hji, sub_zero]
        have hd1 : ‖z i - z j‖ ≤ 1 := by
          simpa [dist_eq_norm] using hdiam (z i) (hz_mem i).1 (z j) (hz_mem j).1
        have hsq1 : ‖z i - z j‖ ^ 2 ≤ 1 := by
          have h0 : 0 ≤ ‖z i - z j‖ := norm_nonneg _
          nlinarith
        have hw_nn : 0 ≤ w i * w j := mul_nonneg (hw_pos i).le (hw_pos j).le
        nlinarith
    have hrhs :
        ∑ i : ι, ∑ j : ι, (w i * w j - if j = i then (w i) ^ 2 else 0) =
          1 - ∑ i : ι, (w i) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
      have hprod : ∑ i : ι, ∑ j : ι, w i * w j = 1 := by
        simp_rw [← Finset.mul_sum, hw_sum, mul_one, hw_sum]
      rw [hprod]
    linarith
  have hcard : Fintype.card ι ≤ 10 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (OMA.S_mo_196319.Space 9) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (OMA.S_mo_196319.Space 9) = 9 := by
      simp [OMA.S_mo_196319.Space]
    omega
  have hcs : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (w i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := w)
    simpa [hw_sum] using h
  have hcard_r : (Fintype.card ι : ℝ) ≤ 10 := by exact_mod_cast hcard
  have hsum_sq_nonneg : 0 ≤ ∑ i : ι, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have hsum_sq_ge : (1 : ℝ) / 10 ≤ ∑ i : ι, (w i) ^ 2 := by nlinarith
  linarith

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1.H1 := by
  intro F hF hdiam
  obtain ⟨p, hpmin⟩ := exists_global_min_radius_sq F hF hdiam
  have hp_hull := mem_convexHull_active F hF p hpmin
  have hR2 : F.sup' hF (fun y => ‖y - p‖ ^ 2) ≤ (9 : ℝ) / 20 :=
    jung_bound_of_mem_convexHull F hF hdiam p hp_hull
  have hball : ∀ x ∈ F, ‖x - p‖ ^ 2 ≤ (9 : ℝ) / 20 := fun x hx =>
    (Finset.le_sup' (fun y => ‖y - p‖ ^ 2) hx).trans hR2
  refine ⟨p, hball, ?_⟩
  intro x hx y hy hxy
  have hsub : (x - p) - (y - p) = x - y := by abel
  have hnorm : ‖(x - p) - (y - p)‖ = 1 := by
    rw [hsub, ← dist_eq_norm]
    exact hxy
  have hexp : ‖(x - p) - (y - p)‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
    rw [norm_sub_sq_real]
  rw [hnorm, one_pow] at hexp
  have hx9 := hball x hx
  have hy9 := hball y hy
  linarith
