import OMAReductions.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1
import Mathlib

/-
Plane extraction for nonzero polynomials in MvPolynomial (Fin 3) ℝ:
repeatedly divide out linear factors defining affine planes contained in Z(P)
via MvPolynomial.finSuccEquiv ℝ 2 and MvPolynomial.rename (Equiv.swap 0 i),
until the residual polynomial Q vanishes on no real affine plane.
-/

namespace Erdos95PlaneDecomposition

open MvPolynomial
open OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1
open OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1

private noncomputable def planePoly (a b c h : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C a * X 0 + C b * X 1 + C c * X 2 + C h

private lemma eval_planePoly (a b c h : ℝ) (x : Fin 3 → ℝ) :
    eval x (planePoly a b c h) = a * x 0 + b * x 1 + c * x 2 + h := by
  simp [planePoly]

private lemma planePoly_ne_zero {a b c h : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    planePoly a b c h ≠ 0 := by
  intro h0
  have hev : ∀ x : Fin 3 → ℝ, a * x 0 + b * x 1 + c * x 2 + h = 0 := by
    intro x
    rw [← eval_planePoly, h0, map_zero]
  have hz := hev 0
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_add] at hz
  rcases hne with ha | hb | hc
  · have h1 := hev (fun i => if i = 0 then 1 else 0)
    simp only [↓reduceIte, mul_one, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero] at h1
    exact ha (by linarith)
  · have h1 := hev (fun i => if i = 1 then 1 else 0)
    simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      show (2 : Fin 3) ≠ 1 by decide, mul_zero, mul_one, zero_add, add_zero] at h1
    exact hb (by linarith)
  · have h1 := hev (fun i => if i = 2 then 1 else 0)
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, mul_zero, mul_one, zero_add] at h1
    exact hc (by linarith)

private lemma totalDegree_planePoly_le (a b c h : ℝ) :
    (planePoly a b c h).totalDegree ≤ 1 := by
  unfold planePoly
  refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private lemma totalDegree_planePoly_eq {a b c h : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (planePoly a b c h).totalDegree = 1 := by
  refine le_antisymm (totalDegree_planePoly_le a b c h) ?_
  by_contra! hlt
  have hd0 : (planePoly a b c h).totalDegree = 0 := by omega
  let r : ℝ := (planePoly a b c h).coeff 0
  have hr : planePoly a b c h = C r := totalDegree_eq_zero_iff_eq_C.mp hd0
  have hev : ∀ x : Fin 3 → ℝ, a * x 0 + b * x 1 + c * x 2 + h = r := by
    intro x
    conv_lhs => rw [← eval_planePoly, hr, eval_C]
  have hz := hev 0
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_add] at hz
  rcases hne with ha | hb | hc
  · have h1 := hev (fun i => if i = 0 then 1 else 0)
    simp only [↓reduceIte, mul_one, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, mul_zero, add_zero] at h1
    exact ha (by linarith)
  · have h1 := hev (fun i => if i = 1 then 1 else 0)
    simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      show (2 : Fin 3) ≠ 1 by decide, mul_zero, mul_one, zero_add, add_zero] at h1
    exact hb (by linarith)
  · have h1 := hev (fun i => if i = 2 then 1 else 0)
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, mul_zero, mul_one, zero_add] at h1
    exact hc (by linarith)

private lemma totalDegree_mul_eq {p q : MvPolynomial (Fin 3) ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  refine le_antisymm (totalDegree_mul p q) ?_
  let B : ℕ := p.totalDegree + q.totalDegree + 2
  let B2 : ℕ := B * B
  let B3 : ℕ := B * B2
  have hB2_pos : 0 < B2 := by dsimp [B2, B]; positivity
  have hB3_pos : 0 < B3 := by dsimp [B3]; positivity
  have base_eq : ∀ {M a₁ a₂ r₁ r₂ : ℕ}, r₁ < M → r₂ < M →
      a₁ * M + r₁ = a₂ * M + r₂ → a₁ = a₂ ∧ r₁ = r₂ := by
    intro M a₁ a₂ r₁ r₂ h₁ h₂ heq
    have ha : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : a₁ + 1 ≤ a₂ := h; nlinarith
      · have : a₂ + 1 ≤ a₁ := h; nlinarith
    exact ⟨ha, by subst ha; omega⟩
  have base_le : ∀ {M a₁ a₂ r₁ r₂ : ℕ}, r₁ < M → r₂ < M →
      a₁ * M + r₁ ≤ a₂ * M + r₂ → a₁ ≤ a₂ := by
    intro M a₁ a₂ r₁ r₂ h₁ h₂ hle
    by_contra! hgt
    have : a₂ + 1 ≤ a₁ := hgt
    nlinarith
  let score : (Fin 3 →₀ ℕ) → ℕ := fun d =>
    (d 0 + d 1 + d 2) * B3 + d 0 * B2 + d 1 * B + d 2
  have hscore_add : ∀ d₁ d₂ : Fin 3 →₀ ℕ, score (d₁ + d₂) = score d₁ + score d₂ := by
    intro d₁ d₂
    dsimp [score]
    ring
  have hsum_deg : ∀ (r : MvPolynomial (Fin 3) ℝ) (d : Fin 3 →₀ ℕ),
      d ∈ r.support → d 0 + d 1 + d 2 ≤ r.totalDegree := by
    intro r d hd
    have hs : d.sum (fun _ k => k) ≤ r.totalDegree := le_totalDegree hd
    have hfin : d.sum (fun _ k => k) = d 0 + d 1 + d 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    omega
  have hdeg_lt_B : ∀ (r : MvPolynomial (Fin 3) ℝ) (d : Fin 3 →₀ ℕ),
      r.totalDegree + 1 < B → d ∈ r.support → d 0 + d 1 + d 2 < B := by
    intro r d hr hd
    exact lt_of_le_of_lt (hsum_deg r d hd) (by omega)
  have hrem_lt_B2 : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 < B → d 1 * B + d 2 < B2 := by
    intro d hd
    have h1 : d 1 + 1 ≤ B := by omega
    have h2 : d 2 < B := by omega
    dsimp [B2]
    nlinarith
  have hrem_lt_B3 : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 < B →
      d 0 * B2 + d 1 * B + d 2 < B3 := by
    intro d hd
    have h0 : d 0 + 1 ≤ B := by omega
    have hr2 := hrem_lt_B2 d hd
    dsimp [B3]
    nlinarith
  have hscore_inj : ∀ d₁ d₂ : Fin 3 →₀ ℕ,
      d₁ 0 + d₁ 1 + d₁ 2 < B → d₂ 0 + d₂ 1 + d₂ 2 < B → score d₁ = score d₂ → d₁ = d₂ := by
    intro d₁ d₂ h₁ h₂ hsc
    dsimp [score] at hsc
    have hsc' : (d₁ 0 + d₁ 1 + d₁ 2) * B3 + (d₁ 0 * B2 + d₁ 1 * B + d₁ 2) =
        (d₂ 0 + d₂ 1 + d₂ 2) * B3 + (d₂ 0 * B2 + d₂ 1 * B + d₂ 2) := by
      linarith
    have ⟨_, hr⟩ := base_eq (hrem_lt_B3 d₁ h₁) (hrem_lt_B3 d₂ h₂) hsc'
    have hr' : d₁ 0 * B2 + (d₁ 1 * B + d₁ 2) = d₂ 0 * B2 + (d₂ 1 * B + d₂ 2) := by linarith
    have ⟨h0, hr''⟩ := base_eq (hrem_lt_B2 d₁ h₁) (hrem_lt_B2 d₂ h₂) hr'
    have ⟨h1, h2⟩ := base_eq (by omega : d₁ 2 < B) (by omega : d₂ 2 < B) hr''
    ext i
    fin_cases i <;> assumption
  have hex_top : ∀ (r : MvPolynomial (Fin 3) ℝ), r ≠ 0 → r.totalDegree + 1 < B →
      ∃ d ∈ r.support, d 0 + d 1 + d 2 = r.totalDegree ∧
        ∀ e ∈ r.support, score e ≤ score d := by
    intro r hr hrB
    have hrs : r.support.Nonempty := support_nonempty.mpr hr
    obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image r.support score hrs
    refine ⟨d, hd, le_antisymm (hsum_deg r d hd) ?_, hmax⟩
    obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.exists_mem_eq_sup r.support hrs (fun e => e.sum (fun _ k => k))
    have he₀_deg : r.totalDegree ≤ e₀ 0 + e₀ 1 + e₀ 2 := by
      have h1 : r.totalDegree = e₀.sum (fun _ k => k) := by rw [totalDegree, ← he₀_eq]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      omega
    have hle : (e₀ 0 + e₀ 1 + e₀ 2) * B3 + (e₀ 0 * B2 + e₀ 1 * B + e₀ 2) ≤
        (d 0 + d 1 + d 2) * B3 + (d 0 * B2 + d 1 * B + d 2) := by
      have hm := hmax e₀ he₀
      dsimp [score] at hm
      linarith
    have hdeg_le := base_le (hrem_lt_B3 e₀ (hdeg_lt_B r e₀ hrB he₀))
      (hrem_lt_B3 d (hdeg_lt_B r d hrB hd)) hle
    omega
  obtain ⟨dp, hdp, hdp_deg, hdp_max⟩ := hex_top p hp (by omega)
  obtain ⟨dq, hdq, hdq_deg, hdq_max⟩ := hex_top q hq (by omega)
  have hcoeff : (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
    rw [coeff_mul, Finset.sum_eq_single (dp, dq)]
    · intro ab hab hne
      have hab_sum : ab.1 + ab.2 = dp + dq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : ab.1 ∈ p.support
      · by_cases hb : ab.2 ∈ q.support
        · exfalso
          have hsa := hdp_max ab.1 ha
          have hsb := hdq_max ab.2 hb
          have hsum_sc : score ab.1 + score ab.2 = score dp + score dq := by
            rw [← hscore_add ab.1 ab.2, hab_sum, hscore_add]
          have ha_eq : score ab.1 = score dp := by omega
          have hb_eq : score ab.2 = score dq := by omega
          have ha' := hscore_inj ab.1 dp (hdeg_lt_B p ab.1 (by omega) ha)
            (hdeg_lt_B p dp (by omega) hdp) ha_eq
          have hb' := hscore_inj ab.2 dq (hdeg_lt_B q ab.2 (by omega) hb)
            (hdeg_lt_B q dq (by omega) hdq) hb_eq
          exact hne (Prod.ext ha' hb')
        · simp [notMem_support_iff.mp hb]
      · simp [notMem_support_iff.mp ha]
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  have hne0 : (p * q).coeff (dp + dq) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (mem_support_iff.mp hdp) (mem_support_iff.mp hdq)
  have hmem : dp + dq ∈ (p * q).support := mem_support_iff.mpr hne0
  have hle := le_totalDegree hmem
  have hfin : (dp + dq).sum (fun _ k => k) = (dp 0 + dp 1 + dp 2) + (dq 0 + dq 1 + dq 2) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    have hfa : ∀ k : Fin 3, (dp + dq) k = dp k + dq k := fun _ => rfl
    simp_rw [hfa]
    ring
  omega

private lemma eval_finSuccEquiv_eq (P : MvPolynomial (Fin 3) ℝ) (R : MvPolynomial (Fin 2) ℝ)
    (y : Fin 2 → ℝ) :
    eval y ((finSuccEquiv ℝ 2 P).eval R) = eval (Fin.cons (eval y R) y) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have hc : finSuccEquiv ℝ 2 (C r) = Polynomial.C (C r) := by
      simpa [MvPolynomial.algebraMap_eq] using (finSuccEquiv ℝ 2).commutes r
    simp [hc]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    refine Fin.cases ?_ ?_ i
    · simp [finSuccEquiv_X_zero, Fin.cons]
    · intro j
      simp [finSuccEquiv_X_succ, Fin.cons]

private lemma divide_by_plane_of_a_ne_zero (P : MvPolynomial (Fin 3) ℝ) {a b c h : ℝ}
    (ha : a ≠ 0)
    (hzero : ∀ x : Fin 3 → ℝ, a * x 0 + b * x 1 + c * x 2 + h = 0 → eval x P = 0) :
    ∃ P' : MvPolynomial (Fin 3) ℝ, P = planePoly a b c h * P' := by
  let e := finSuccEquiv ℝ 2
  let R : MvPolynomial (Fin 2) ℝ := C (-b / a) * X 0 + C (-c / a) * X 1 + C (-h / a)
  let p : Polynomial (MvPolynomial (Fin 2) ℝ) := e P
  have heval : ∀ y : Fin 2 → ℝ, eval y (p.eval R) = 0 := by
    intro y
    rw [eval_finSuccEquiv_eq]
    apply hzero
    have hc0 : (Fin.cons (eval y R) y : Fin 3 → ℝ) 0 = eval y R := by simp
    have hc1 : (Fin.cons (eval y R) y : Fin 3 → ℝ) 1 = y 0 := by
      rw [show (1 : Fin 3) = Fin.succ 0 by rfl]
      simp
    have hc2 : (Fin.cons (eval y R) y : Fin 3 → ℝ) 2 = y 1 := by
      rw [show (2 : Fin 3) = Fin.succ 1 by rfl, Fin.cons_succ]
    rw [hc0, hc1, hc2]
    dsimp [R]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  have hroot : p.IsRoot R := MvPolynomial.funext heval
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have he_plane : e (planePoly a b c h) = Polynomial.C (C a) * (Polynomial.X - Polynomial.C R) := by
    have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
    have hc : ∀ r : ℝ, e (C r) = Polynomial.C (C r) := fun r => by
      simpa [MvPolynomial.algebraMap_eq] using e.commutes r
    have h0 : e (X 0) = Polynomial.X := finSuccEquiv_X_zero
    have hs0 : e (X (Fin.succ 0)) = Polynomial.C (X 0) := finSuccEquiv_X_succ
    have hs1 : e (X (Fin.succ 1)) = Polynomial.C (X 1) := finSuccEquiv_X_succ
    simp only [planePoly, R, map_add, map_mul, h1, h2, h0, hs0, hs1, hc]
    rw [mul_sub]
    simp_rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← C_mul]
    rw [mul_div_cancel₀ (-b) ha, mul_div_cancel₀ (-c) ha, mul_div_cancel₀ (-h) ha]
    simp only [map_neg, Polynomial.C_mul]
    ring
  refine ⟨e.symm (Polynomial.C (C a⁻¹) * q), ?_⟩
  apply e.injective
  rw [map_mul, e.apply_symm_apply, he_plane]
  have hca : C a * C a⁻¹ = (1 : MvPolynomial (Fin 2) ℝ) := by
    rw [← C_mul, mul_inv_cancel₀ ha, C_1]
  calc e P = p := rfl
    _ = (Polynomial.X - Polynomial.C R) * q := hq
    _ = (Polynomial.C (C a) * (Polynomial.X - Polynomial.C R)) * (Polynomial.C (C a⁻¹) * q) := by
      rw [mul_assoc, mul_left_comm (Polynomial.X - Polynomial.C R), ← mul_assoc,
        ← Polynomial.C_mul, hca, Polynomial.C_1, one_mul]

private lemma rename_swap_planePoly (a b c h : ℝ) (i₀ : Fin 3) :
    rename (Equiv.swap 0 i₀) (planePoly (if i₀ = 0 then a else if i₀ = 1 then b else c)
      (if i₀ = 0 then b else if i₀ = 1 then a else b)
      (if i₀ = 0 then c else if i₀ = 1 then c else a) h) = planePoly a b c h := by
  fin_cases i₀
  · simp [planePoly]
  · have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    simp [planePoly, hs2]
    ring
  · have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    simp [planePoly, hs1]
    ring

private lemma divide_by_plane (P : MvPolynomial (Fin 3) ℝ) {a b c h : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hzero : ∀ x : Fin 3 → ℝ, a * x 0 + b * x 1 + c * x 2 + h = 0 → eval x P = 0) :
    ∃ P' : MvPolynomial (Fin 3) ℝ, P = planePoly a b c h * P' := by
  have by_swap : ∀ (i₀ : Fin 3) (a' b' c' : ℝ), a' ≠ 0 →
      (rename (Equiv.swap 0 i₀) (planePoly a' b' c' h) = planePoly a b c h) →
      ∃ P' : MvPolynomial (Fin 3) ℝ, P = planePoly a b c h * P' := by
    intro i₀ a' b' c' ha' hren
    let σ := Equiv.swap (0 : Fin 3) i₀
    let Pσ : MvPolynomial (Fin 3) ℝ := rename σ P
    have hcomp : (⇑σ ∘ ⇑σ) = id := funext (fun x => Equiv.swap_apply_self 0 i₀ x)
    have hzeroσ : ∀ y : Fin 3 → ℝ, a' * y 0 + b' * y 1 + c' * y 2 + h = 0 → eval y Pσ = 0 := by
      intro y hy
      dsimp [Pσ]
      rw [eval_rename]
      apply hzero
      have hev := congrArg (eval (y ∘ σ)) hren
      rw [eval_rename, Function.comp_assoc, hcomp, Function.comp_id,
        eval_planePoly, eval_planePoly] at hev
      rw [← hev]
      exact hy
    obtain ⟨Q', hQ'⟩ := divide_by_plane_of_a_ne_zero Pσ ha' hzeroσ
    refine ⟨rename σ Q', ?_⟩
    have hinv : rename σ Pσ = P := by
      dsimp [Pσ]
      rw [rename_rename, hcomp, rename_id_apply]
    calc P = rename σ Pσ := hinv.symm
      _ = rename σ (planePoly a' b' c' h * Q') := by rw [hQ']
      _ = rename σ (planePoly a' b' c' h) * rename σ Q' := map_mul _ _ _
      _ = planePoly a b c h * rename σ Q' := by rw [hren]
  rcases hne with ha | hb | hc
  · exact divide_by_plane_of_a_ne_zero P ha hzero
  · exact by_swap 1 b a c hb (by simpa using rename_swap_planePoly a b c h 1)
  · exact by_swap 2 c b a hc (by simpa using rename_swap_planePoly a b c h 2)

private lemma line_contained_or_quotient_vanishes {P P' : MvPolynomial (Fin 3) ℝ}
    {a b c h : ℝ} {A L : Set (Fin 3 → ℝ)}
    (hP : P = planePoly a b c h * P')
    (hA : A = {x | a * x 0 + b * x 1 + c * x 2 + h = 0})
    (hL : ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d})
    (hLP : ∀ x ∈ L, eval x P = 0)
    (hnot : ¬ L ⊆ A) :
    ∀ x ∈ L, eval x P' = 0 := by
  have hsub : (L ∩ A).Subsingleton := line_crosses_plane_once hL a b c h A hA hnot
  obtain ⟨p, d, hd0, rfl⟩ := hL
  obtain ⟨q, _, hqeval⟩ := evalLinePoly_exists P' p d
  have hq0 : q = 0 := by
    by_contra hqne
    have hinj : Function.Injective (fun t : ℝ => p + t • d) := by
      intro t₁ t₂ heq
      have hsub_vec : (t₁ - t₂) • d = 0 := by
        calc (t₁ - t₂) • d = (p + t₁ • d) - (p + t₂ • d) := by rw [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr heq
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub_vec).resolve_right hd0)
    have hbad : ∃ S : Finset ℝ, q.natDegree + 1 ≤ S.card ∧
        ∀ t ∈ S, p + t • d ∉ A := by
      let T : Finset ℝ := (Finset.range (q.natDegree + 2)).image (fun k : ℕ => (k : ℝ))
      have hTcard : T.card = q.natDegree + 2 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      by_cases hex : ∃ t₀ : ℝ, p + t₀ • d ∈ A
      · obtain ⟨t₀, ht₀⟩ := hex
        refine ⟨T.erase t₀, ?_, fun t ht => ?_⟩
        · have := Finset.pred_card_le_card_erase (s := T) (a := t₀)
          omega
        · intro htA
          have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
          have hpt : p + t • d = p + t₀ • d :=
            hsub ⟨⟨t, rfl⟩, htA⟩ ⟨⟨t₀, rfl⟩, ht₀⟩
          exact hne (hinj hpt)
      · push Not at hex
        exact ⟨T, by omega, fun t _ => hex t⟩
    obtain ⟨S, hScard, hSnotA⟩ := hbad
    have hSroots : S ⊆ q.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hqne, Polynomial.IsRoot.def, hqeval]
      have hmemL : p + t • d ∈ {x | ∃ s : ℝ, x = p + s • d} := ⟨t, rfl⟩
      have hPt := hLP _ hmemL
      rw [hP, map_mul, eval_planePoly] at hPt
      have hF : a * (p + t • d) 0 + b * (p + t • d) 1 + c * (p + t • d) 2 + h ≠ 0 := by
        intro h0
        apply hSnotA t ht
        rw [hA]
        exact h0
      exact (mul_eq_zero.mp hPt).resolve_left hF
    have hcard_le : S.card ≤ q.natDegree := by
      calc S.card ≤ q.roots.toFinset.card := Finset.card_le_card hSroots
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
    omega
  rintro x ⟨t, rfl⟩
  rw [← hqeval, hq0, Polynomial.eval_zero]

end Erdos95PlaneDecomposition

open Erdos95PlaneDecomposition in
theorem OMA.solution : OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H2_R1_H2_R1.H1 := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro P hP hdeg
    by_cases hvan : ∃ a b c h : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
        ∀ x : Fin 3 → ℝ, a * x 0 + b * x 1 + c * x 2 + h = 0 → MvPolynomial.eval x P = 0
    · obtain ⟨a, b, c, h, hne, hzero⟩ := hvan
      obtain ⟨P', hPP'⟩ := divide_by_plane P hne hzero
      have hP'ne : P' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hPP'
        exact hP hPP'
      have hFne : planePoly a b c h ≠ 0 := planePoly_ne_zero hne
      have htot : P.totalDegree = 1 + P'.totalDegree := by
        rw [hPP', totalDegree_mul_eq hFne hP'ne, totalDegree_planePoly_eq hne]
      have hDpos : 1 ≤ D := by omega
      have hP'deg : P'.totalDegree ≤ D - 1 := by omega
      obtain ⟨planes', Q, hpc', hshape', hQne, hQdeg, hnoplane, hclass'⟩ :=
        ih (D - 1) (by omega) P' hP'ne hP'deg
      let A : Set (Fin 3 → ℝ) := {x | a * x 0 + b * x 1 + c * x 2 + h = 0}
      refine ⟨insert A planes', Q, ?_, ?_, hQne, by omega, hnoplane, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB'
        · exact ⟨a, b, c, h, hne, rfl⟩
        · exact hshape' B hB'
      · intro L hL hLP
        by_cases hLA : L ⊆ A
        · exact Or.inl ⟨A, Finset.mem_insert_self _ _, hLA⟩
        · have hLP' := line_contained_or_quotient_vanishes hPP' rfl hL hLP hLA
          rcases hclass' L hL hLP' with ⟨B, hB, hLB⟩ | hLQ
          · exact Or.inl ⟨B, Finset.mem_insert_of_mem hB, hLB⟩
          · exact Or.inr hLQ
    · push Not at hvan
      refine ⟨∅, P, by simp, fun A hA => (Finset.notMem_empty A hA).elim, hP, hdeg, ?_, ?_⟩
      · intro a b c h hne
        exact hvan a b c h hne
      · intro L _ hLP
        exact Or.inr hLP
