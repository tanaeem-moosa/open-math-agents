import OMAReductions.R_arxiv_2511_03668_R2
import Mathlib

/-
Blokhuis (1984) polynomial-method bound for Euclidean two-distance sets:
for X in R^d with pairwise distances in {a, b} (a, b > 0),
the functions P_x(y) = (||y - x||^2 - a^2)(||y - x||^2 - b^2) for x in X together with
1 and the coordinate projections y_i form a linearly independent family in the
((d + 2).choose 2 + d + 1)-dimensional span of 1, y_i, y_i*y_j, ||y||^2*y_i, ||y||^4.
-/

noncomputable section

private def P_fun {d : ℕ} (a b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖y - x‖ ^ 2 - a ^ 2) * (‖y - x‖ ^ 2 - b ^ 2)

private def L0_fun {d : ℕ} (_ : EuclideanSpace ℝ (Fin d)) : ℝ := 1

private def L1_fun {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) : ℝ := y i

private def quadBasis {d : ℕ} (p : Sym2 (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.lift ⟨fun i j => y i * y j, fun i j => mul_comm (y i) (y j)⟩

private abbrev BasisIdx (d : ℕ) :=
  Unit ⊕ Fin d ⊕ Sym2 (Fin d) ⊕ Option (Fin d)

private def basisFun (d : ℕ) : BasisIdx d → (EuclideanSpace ℝ (Fin d) → ℝ)
  | Sum.inl () => fun y => ‖y‖ ^ 4
  | Sum.inr (Sum.inl i) => fun y => ‖y‖ ^ 2 * y i
  | Sum.inr (Sum.inr (Sum.inl p)) => quadBasis p
  | Sum.inr (Sum.inr (Sum.inr none)) => L0_fun
  | Sum.inr (Sum.inr (Sum.inr (some i))) => L1_fun i

private lemma card_basisIdx (d : ℕ) :
    Fintype.card (BasisIdx d) = (d + 2).choose 2 + (d + 1) := by
  rw [Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
  simp only [BasisIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Fintype.card_option, Sym2.card]
  omega

private lemma norm_sub_sq_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * (∑ i : Fin d, x i * y i) + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : ∀ i : Fin d, ‖(y - x) i‖ ^ 2 = ‖y i‖ ^ 2 - 2 * (x i * y i) + ‖x i‖ ^ 2 := by
    intro i
    rw [PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, sq_abs]
    ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma norm_smul_single_sub_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (t : ℝ) :
    ‖t • EuclideanSpace.single j (1 : ℝ) - x‖ ^ 2 = t ^ 2 - 2 * x j * t + ‖x‖ ^ 2 := by
  rw [norm_sub_sq_eq]
  have hn : ‖t • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [PiLp.smul_apply, PiLp.single_apply]
  have hs : ∑ i : Fin d, x i * (t • EuclideanSpace.single j (1 : ℝ)) i = x j * t := by
    simp [PiLp.smul_apply, PiLp.single_apply]
  rw [hn, hs]
  ring

private lemma P_fun_mem_span {d : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P_fun a b x ∈ Submodule.span ℝ (Set.range (basisFun d)) := by
  let W := Submodule.span ℝ (Set.range (basisFun d))
  let u : ℝ := ‖x‖ ^ 2 - a ^ 2
  let v : ℝ := ‖x‖ ^ 2 - b ^ 2
  have heq : P_fun a b x =
      basisFun d (Sum.inl ()) +
      ∑ i : Fin d, (-4 * x i) • basisFun d (Sum.inr (Sum.inl i)) +
      ∑ i : Fin d, (u + v) • basisFun d (Sum.inr (Sum.inr (Sum.inl s(i, i)))) +
      ∑ i : Fin d, ∑ j : Fin d,
        (4 * (x i * x j)) • basisFun d (Sum.inr (Sum.inr (Sum.inl s(i, j)))) +
      ∑ i : Fin d, (-2 * (u + v) * x i) • basisFun d (Sum.inr (Sum.inr (Sum.inr (some i)))) +
      (u * v) • basisFun d (Sum.inr (Sum.inr (Sum.inr none))) := by
    ext y
    simp only [P_fun, norm_sub_sq_eq, basisFun, quadBasis, L0_fun, L1_fun,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Sym2.lift_mk]
    have hy4 : ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
    have hy2 : ∑ i : Fin d, y i * y i = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hsum1 : ∑ i : Fin d, (-4 * x i) * (‖y‖ ^ 2 * y i) =
        -4 * ‖y‖ ^ 2 * (∑ i : Fin d, x i * y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsum2 : ∑ i : Fin d, (u + v) * (y i * y i) = (u + v) * ‖y‖ ^ 2 := by
      rw [← Finset.mul_sum, hy2]
    have hsum3 : ∑ i : Fin d, ∑ j : Fin d, (4 * (x i * x j)) * (y i * y j) =
        4 * (∑ i : Fin d, x i * y i) ^ 2 := by
      have hsq : (∑ i : Fin d, x i * y i) ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d, (x i * y i) * (x j * y j) := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum4 : ∑ i : Fin d, (-2 * (u + v) * x i) * y i =
        -2 * (u + v) * (∑ i : Fin d, x i * y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hy4, hsum1, hsum2, hsum3, hsum4]
    dsimp only [u, v]
    ring
  rw [heq]
  refine Submodule.add_mem W (Submodule.add_mem W (Submodule.add_mem W
    (Submodule.add_mem W (Submodule.add_mem W
      (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
      (Submodule.sum_mem W fun i _ => Submodule.smul_mem W _
        (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)))
      (Submodule.sum_mem W fun i _ => Submodule.smul_mem W _
        (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl s(i, i))), rfl⟩)))
      (Submodule.sum_mem W fun i _ => Submodule.sum_mem W fun j _ => Submodule.smul_mem W _
        (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl s(i, j))), rfl⟩)))
      (Submodule.sum_mem W fun i _ => Submodule.smul_mem W _
        (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (some i))), rfl⟩)))
      (Submodule.smul_mem W _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr none)), rfl⟩))

private lemma quartic_coeff_zero {A4 A3 A2 A1 A0 : ℝ}
    (h : ∀ t : ℝ, A4 * t ^ 4 + A3 * t ^ 3 + A2 * t ^ 2 + A1 * t + A0 = 0) :
    A4 = 0 ∧ A3 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  norm_num at h0 h1 hm1 h2 hm2
  exact ⟨by linarith, by linarith⟩

private lemma blokhuis_linearIndependent {d : ℕ} (hd : 0 < d)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    LinearIndependent ℝ (fun z : X ⊕ Option (Fin d) => match z with
      | Sum.inl x => P_fun a b x.1
      | Sum.inr none => L0_fun
      | Sum.inr (some i) => L1_fun i) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  let c : X → ℝ := fun x => g (Sum.inl x)
  let b0 : ℝ := g (Sum.inr none)
  let beta : Fin d → ℝ := fun i => g (Sum.inr (some i))
  have hg_eval : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ x : X, c x * P_fun a b x.1 y) + b0 + ∑ i : Fin d, beta i * y i = 0 := by
    intro y
    have h0 := congrFun hg y
    simp only [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_option,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, L0_fun, L1_fun, mul_one] at h0
    linarith [h0]
  have hcoord : ∀ j : Fin d,
      (∑ x : X, c x) = 0 ∧ (∑ x : X, c x * x.1 j) = 0 := by
    intro j
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    let u : X → ℝ := fun x => ‖x.1‖ ^ 2 - a ^ 2
    let v : X → ℝ := fun x => ‖x.1‖ ^ 2 - b ^ 2
    have hpoly : ∀ t : ℝ,
        (∑ x : X, c x) * t ^ 4 +
        (-4 * ∑ x : X, c x * x.1 j) * t ^ 3 +
        (∑ x : X, c x * (4 * x.1 j ^ 2 + u x + v x)) * t ^ 2 +
        (beta j + ∑ x : X, c x * (-2 * x.1 j * (u x + v x))) * t +
        (b0 + ∑ x : X, c x * (u x * v x)) = 0 := by
      intro t
      have ht := hg_eval (t • e)
      have hP : ∀ x : X, P_fun a b x.1 (t • e) =
          t ^ 4 + (-4 * x.1 j) * t ^ 3 + (4 * x.1 j ^ 2 + u x + v x) * t ^ 2 +
          (-2 * x.1 j * (u x + v x)) * t + (u x * v x) := by
        intro x
        dsimp only [P_fun, e]
        rw [norm_smul_single_sub_sq x.1 j t]
        dsimp only [u, v]
        ring
      have hlin : ∑ i : Fin d, beta i * (t • e) i = beta j * t := by
        simp [e, PiLp.smul_apply]
      simp_rw [hP] at ht
      rw [hlin] at ht
      have hterm : ∀ x : X, c x * (t ^ 4 + (-4 * x.1 j) * t ^ 3 +
          (4 * x.1 j ^ 2 + u x + v x) * t ^ 2 + (-2 * x.1 j * (u x + v x)) * t + u x * v x) =
          c x * t ^ 4 + (c x * (-4 * x.1 j)) * t ^ 3 +
          (c x * (4 * x.1 j ^ 2 + u x + v x)) * t ^ 2 +
          (c x * (-2 * x.1 j * (u x + v x))) * t + c x * (u x * v x) := fun x => by ring
      have h3eq : ∑ x : X, c x * (-4 * x.1 j) = -4 * ∑ x : X, c x * x.1 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hsplit : ∑ x : X, c x * (t ^ 4 + (-4 * x.1 j) * t ^ 3 +
          (4 * x.1 j ^ 2 + u x + v x) * t ^ 2 + (-2 * x.1 j * (u x + v x)) * t + u x * v x) =
          (∑ x : X, c x) * t ^ 4 + (-4 * ∑ x : X, c x * x.1 j) * t ^ 3 +
          (∑ x : X, c x * (4 * x.1 j ^ 2 + u x + v x)) * t ^ 2 +
          (∑ x : X, c x * (-2 * x.1 j * (u x + v x))) * t +
          (∑ x : X, c x * (u x * v x)) := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, h3eq]
      linarith
    obtain ⟨h4, h3⟩ := quartic_coeff_zero hpoly
    exact ⟨h4, by linarith⟩
  have hsum_c : ∑ x : X, c x = 0 := (hcoord ⟨0, hd⟩).1
  have hsum_cx : ∀ j : Fin d, ∑ x : X, c x * x.1 j = 0 := fun j => (hcoord j).2
  have hz_eq : ∀ z : X, c z * (a ^ 2 * b ^ 2) + b0 + ∑ i : Fin d, beta i * z.1 i = 0 := by
    intro z
    have hz := hg_eval z.1
    have hsumP : ∑ x : X, c x * P_fun a b x.1 z.1 = c z * P_fun a b z.1 z.1 := by
      refine Finset.sum_eq_single z ?_ (fun h => absurd (Finset.mem_univ z) h)
      intro x _ hxz
      have hne : x.1 ≠ z.1 := fun he => hxz (Subtype.ext he)
      have hnorm : ‖z.1 - x.1‖ = a ∨ ‖z.1 - x.1‖ = b := by
        rw [← dist_eq_norm]
        simpa only [dist_comm] using hdist x.1 x.2 z.1 z.2 hne
      have hP0 : P_fun a b x.1 z.1 = 0 := by
        rcases hnorm with hna | hnb
        · simp [P_fun, hna]
        · simp [P_fun, hnb]
      simp [hP0]
    have hPzz : P_fun a b z.1 z.1 = a ^ 2 * b ^ 2 := by simp [P_fun]
    rw [hsumP, hPzz] at hz
    exact hz
  have hsum_sq : (a ^ 2 * b ^ 2) * ∑ z : X, c z ^ 2 = 0 := by
    have h0 : ∑ z : X, c z * (c z * (a ^ 2 * b ^ 2) + b0 + ∑ i : Fin d, beta i * z.1 i) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [hz_eq z, mul_zero]
    have h1 : ∑ z : X, c z * (c z * (a ^ 2 * b ^ 2) + b0 + ∑ i : Fin d, beta i * z.1 i) =
        (a ^ 2 * b ^ 2) * ∑ z : X, c z ^ 2 + b0 * ∑ z : X, c z +
        ∑ i : Fin d, beta i * ∑ z : X, c z * z.1 i := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun z _ => by ring
        · refine Finset.sum_congr rfl fun z _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1, hsum_c, mul_zero, add_zero] at h0
    have h2 : ∑ i : Fin d, beta i * ∑ z : X, c z * z.1 i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsum_cx i, mul_zero]
    rw [h2, add_zero] at h0
    exact h0
  have hc0 : ∀ z : X, c z = 0 := by
    have hab : a ^ 2 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hb.ne')
    have hsq0 : ∑ z : X, c z ^ 2 = 0 := (mul_eq_zero.mp hsum_sq).resolve_left hab
    have hsqz : ∀ z ∈ (Finset.univ : Finset X), c z ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (c z)).mp hsq0
    intro z
    exact sq_eq_zero_iff.mp (hsqz z (Finset.mem_univ z))
  have hb0 : b0 = 0 := by
    have h0 := hg_eval 0
    simp only [hc0, zero_mul, Finset.sum_const_zero, zero_add, PiLp.zero_apply,
      mul_zero, add_zero] at h0
    exact h0
  have hbeta : ∀ i : Fin d, beta i = 0 := by
    intro i
    have hi := hg_eval (EuclideanSpace.single i (1 : ℝ))
    simp only [hc0, zero_mul, Finset.sum_const_zero, zero_add, hb0,
      PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    exact hi
  rintro (x | none | i)
  · exact hc0 x
  · exact hb0
  · exact hbeta i

theorem OMA.solution : OMA.R_arxiv_2511_03668_R2.H1 := by
  classical
  intro d X a b ha hb hdist
  by_cases hd0 : d = 0
  · subst hd0
    have hcard : X.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => by
      ext i
      exact Fin.elim0 i
    simpa using hcard
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let F : (X ⊕ Option (Fin d)) → (EuclideanSpace ℝ (Fin d) → ℝ) := fun z =>
      match z with
      | Sum.inl x => P_fun a b x.1
      | Sum.inr none => L0_fun
      | Sum.inr (some i) => L1_fun i
    have hli : LinearIndependent ℝ F :=
      blokhuis_linearIndependent hd X a b ha hb hdist
    let W := Submodule.span ℝ (Set.range (basisFun d))
    have hmem : ∀ z : X ⊕ Option (Fin d), F z ∈ W := by
      rintro (x | none | i)
      · exact P_fun_mem_span a b x.1
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr none)), rfl⟩
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (some i))), rfl⟩
    let F' : (X ⊕ Option (Fin d)) → W := fun z => ⟨F z, hmem z⟩
    have hli' : LinearIndependent ℝ F' := LinearIndependent.of_comp W.subtype hli
    have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    have hcard1 : Fintype.card (X ⊕ Option (Fin d)) ≤ Module.finrank ℝ W :=
      hli'.fintype_card_le_finrank
    have hcard2 : Module.finrank ℝ W ≤ Fintype.card (BasisIdx d) := by
      refine (finrank_span_le_card (Set.range (basisFun d))).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hle := hcard1.trans hcard2
    rw [card_basisIdx, Fintype.card_sum, Fintype.card_coe, Fintype.card_option, Fintype.card_fin] at hle
    omega
