import OMAReductions.R_mo_364543_R1_H3_R1
import Mathlib

-- Step mo-364543.R1.H3.R1.H1: no hairpin at a face-supported vertex of γ
-- Credit: @tanaeem-moosa

open OMA.S_mo_364543

namespace Mo364543H1

private lemma direction_norm_eq_one {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma direction_swap (a b : E) : direction b a = -direction a b := by
  simp only [direction]
  rw [← neg_sub b a, norm_neg, smul_neg]

private lemma smul_direction {a b : E} (h : a ≠ b) : ‖b - a‖ • direction a b = b - a := by
  have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  simp only [direction, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma collinear_of_direction_add_eq_zero {a b c : E} (hab : a ≠ b) (hcb : c ≠ b)
    (h : direction a b + direction c b = 0) : Collinear ℝ ({a, b, c} : Set E) := by
  have hdir : direction a b = direction b c := by
    rw [direction_swap c b]
    exact eq_neg_of_add_eq_zero_left h
  rw [collinear_iff_of_mem (show b ∈ ({a, b, c} : Set E) by simp)]
  refine ⟨direction a b, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx
  · subst hx
    refine ⟨-‖b - x‖, ?_⟩
    rw [neg_smul, smul_direction hab, vadd_eq_add]
    abel
  · subst hx; exact ⟨0, by simp⟩
  · subst hx
    refine ⟨‖x - b‖, ?_⟩
    rw [hdir, smul_direction hcb.symm, vadd_eq_add]
    abel

private lemma mem_of_mem_zip_tail {γ : List E} {p : E × E} (hp : p ∈ γ.zip γ.tail) :
    p.1 ∈ γ ∧ p.2 ∈ γ := by
  have h1 := List.of_mem_zip hp
  exact ⟨h1.1, List.mem_of_mem_tail h1.2⟩

private lemma ne_of_mem_zip_tail {γ : List E} (hγ : IsRope γ) {p : E × E}
    (hp : p ∈ γ.zip γ.tail) : p.1 ≠ p.2 := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨i, hi, rfl⟩
  have hlen : (γ.zip γ.tail).length = γ.length - 1 := by simp
  have hi1 : i + 1 < γ.length := by omega
  have hget : (γ.zip γ.tail)[i]'hi = (γ[i]'(by omega), γ[i + 1]'hi1) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hget]
  exact hγ i hi1

private lemma force_eq_zero_of_not_mem {γ : List E} {z : E} (hz : z ∉ γ) : force γ z = 0 := by
  classical
  simp only [force]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩
  have hmem := mem_of_mem_zip_tail hp
  have h1 : z ≠ p.1 := fun h => hz (h ▸ hmem.1)
  have h2 : z ≠ p.2 := fun h => hz (h ▸ hmem.2)
  simp [h1, h2]

private lemma zip_tail_append_cons (l1 : List E) (a : E) (l2 : List E) :
    (l1 ++ a :: l2).zip (l1 ++ a :: l2).tail =
      (l1 ++ [a]).zip (l1 ++ [a]).tail ++ (a :: l2).zip l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.cons_eq_cons, true_and]
      exact ih

private lemma force_split_cons (l1 : List E) (a : E) (l2 : List E) (z : E) :
    force (l1 ++ a :: l2) z = force (l1 ++ [a]) z + force (a :: l2) z := by
  classical
  simp only [force]
  rw [zip_tail_append_cons l1 a l2, List.map_append, List.sum_append]
  rfl

private lemma force_cons_cons (a b : E) (l : List E) (z : E) :
    force (a :: b :: l) z =
      (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b) +
        force (b :: l) z := by
  classical
  simp only [force, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

private lemma force_single (a : E) (z : E) : force [a] z = 0 := by
  classical
  simp [force]

private lemma force_nodup_at {γ : List E} (hnd : γ.Nodup) {k : ℕ} (hk : k < γ.length) :
    force γ γ[k] =
      (if h0 : 0 < k then direction (γ[k - 1]'(by omega)) γ[k] else 0) +
      (if h1 : k + 1 < γ.length then direction (γ[k + 1]'h1) γ[k] else 0) := by
  set b := γ[k]
  set l1 := γ.take k
  set l2 := γ.drop (k + 1)
  have hsplit : γ = l1 ++ b :: l2 := by
    have h1 : γ.take k ++ γ.drop k = γ := List.take_append_drop k γ
    have h2 : γ.drop k = b :: l2 := List.drop_eq_getElem_cons hk
    rw [← h2, h1]
  have hnd' : (l1 ++ b :: l2).Nodup := hsplit ▸ hnd
  rw [List.nodup_append] at hnd'
  have hb1 : b ∉ l1 := fun h => hnd'.2.2 b h b (List.mem_cons_self ..) rfl
  have hb2 : b ∉ l2 := (List.nodup_cons.mp hnd'.2.1).1
  have hleft : force (l1 ++ [b]) b =
      if h0 : 0 < k then direction (γ[k - 1]'(by omega)) b else 0 := by
    by_cases h0 : 0 < k
    · rw [dif_pos h0]
      have htake : l1 = γ.take (k - 1) ++ [γ[k - 1]'(by omega)] := by
        apply List.ext_getElem
        · simp [l1]; omega
        · intro j hj1 hj2
          by_cases hj : j < k - 1
          · simp [l1, List.getElem_append_left, hj]
          · have hjeq : j = k - 1 := by simp [l1] at hj1; omega
            subst hjeq
            rw [List.getElem_take, List.getElem_append_right (by simp)]
            have hsub0 : k - 1 - (γ.take (k - 1)).length = 0 := by simp; omega
            simp [hsub0]
      set a := γ[k - 1]'(by omega)
      have hba : b ∉ γ.take (k - 1) ++ [a] := htake ▸ hb1
      have hb_rest : b ∉ γ.take (k - 1) := fun h => hba (List.mem_append_left _ h)
      have hba_ne : b ≠ a := fun h => hba (by simp [h])
      have hl1b : l1 ++ [b] = γ.take (k - 1) ++ a :: [b] := by rw [htake]; simp
      rw [hl1b, force_split_cons]
      have hzero : force (γ.take (k - 1) ++ [a]) b = 0 := by
        apply force_eq_zero_of_not_mem
        intro hm
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hb_rest hm
        · exact hba_ne hm
      rw [hzero, zero_add, force_cons_cons, force_single, add_zero]
      simp [hba_ne]
    · rw [dif_neg h0]
      have hk0 : k = 0 := by omega
      have hl1_nil : l1 = [] := by simp [l1, hk0]
      rw [hl1_nil, List.nil_append, force_single]
  have hright : force (b :: l2) b =
      if h1 : k + 1 < γ.length then direction (γ[k + 1]'h1) b else 0 := by
    by_cases h1 : k + 1 < γ.length
    · rw [dif_pos h1]
      have hdrop : l2 = γ[k + 1]'h1 :: γ.drop (k + 2) := List.drop_eq_getElem_cons h1
      set c := γ[k + 1]'h1
      have hbc_mem : b ∉ c :: γ.drop (k + 2) := hdrop ▸ hb2
      have hbc : b ≠ c := fun h => hbc_mem (by simp [h])
      rw [hdrop, force_cons_cons, force_eq_zero_of_not_mem hbc_mem, add_zero]
      simp only [hbc, ↓reduceIte, zero_sub, neg_smul, one_smul]
      rw [direction_swap b c]
    · rw [dif_neg h1]
      have hl2_nil : l2 = [] := List.drop_eq_nil_of_le (by omega)
      rw [hl2_nil, force_single]
  conv_lhs => rw [hsplit]
  rw [force_split_cons, hleft, hright]

private lemma map_list_sum_linear (L : E →ₗ[ℝ] ℝ) (l : List E) :
    L l.sum = (l.map L).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [map_add, ih]

private lemma inner_list_sum_left (l : List E) (e : E) :
    @inner ℝ E _ l.sum e = (l.map fun v => @inner ℝ E _ v e).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [inner_add_left, ih]

private lemma eq_zero_of_mem_of_sum_eq_zero {l : List ℝ}
    (hnn : ∀ r ∈ l, 0 ≤ r) (hsum : l.sum = 0) {r : ℝ} (hr : r ∈ l) : r = 0 := by
  induction l with
  | nil => simp at hr
  | cons a tl ih =>
    simp only [List.sum_cons] at hsum
    have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
    have htl_nn : ∀ x ∈ tl, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have htl_sum : 0 ≤ tl.sum := List.sum_nonneg htl_nn
    have ha0 : a = 0 := by linarith
    have htl0 : tl.sum = 0 := by linarith
    rcases List.mem_cons.mp hr with rfl | hrtl
    · exact ha0
    · exact ih htl_nn htl0 hrtl

private lemma mem_convexHull_face {S F : Set E} (L : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hS : ∀ x ∈ S, L x ≤ c) (hF : ∀ x ∈ S, L x = c → x ∈ F)
    {y : E} (hy : y ∈ convexHull ℝ S) (hLy : L y = c) :
    y ∈ convexHull ℝ F := by
  set T : Set E := {z : E | L z < c ∨ (L z = c ∧ z ∈ convexHull ℝ F)}
  have hST : S ⊆ T := by
    intro x hx
    rcases lt_or_eq_of_le (hS x hx) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, subset_convexHull ℝ F (hF x hx heq)⟩
  have hTconv : Convex ℝ T := by
    intro x hx y' hy' a b' ha hb' hab
    have hLx : L x ≤ c := by rcases hx with h | ⟨h, _⟩ <;> linarith
    have hLy' : L y' ≤ c := by rcases hy' with h | ⟨h, _⟩ <;> linarith
    have hLcomb : L (a • x + b' • y') = a * L x + b' * L y' := by
      simp [map_add, map_smul, smul_eq_mul]
    have hle : L (a • x + b' • y') ≤ c := by
      rw [hLcomb]
      have h1 := mul_le_mul_of_nonneg_left hLx ha
      have h2 := mul_le_mul_of_nonneg_left hLy' hb'
      linarith [show a * c + b' * c = c by rw [← add_mul, hab, one_mul]]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_cases ha0 : a = 0
      · have hb1 : b' = 1 := by linarith
        have hy_eq : a • x + b' • y' = y' := by rw [ha0, hb1, zero_smul, one_smul, zero_add]
        rw [hy_eq] at heq ⊢
        rcases hy' with h | ⟨_, hmem⟩
        · linarith
        · exact hmem
      · by_cases hb0 : b' = 0
        · have ha1 : a = 1 := by linarith
          have hx_eq : a • x + b' • y' = x := by rw [ha1, hb0, one_smul, zero_smul, add_zero]
          rw [hx_eq] at heq ⊢
          rcases hx with h | ⟨_, hmem⟩
          · linarith
          · exact hmem
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hbpos : 0 < b' := lt_of_le_of_ne hb' (Ne.symm hb0)
          have hLx_eq : L x = c := by
            apply le_antisymm hLx
            by_contra hlt
            push_neg at hlt
            have h1 := mul_lt_mul_of_pos_left hlt hapos
            have h2 := mul_le_mul_of_nonneg_left hLy' hb'
            linarith [show a * c + b' * c = c by rw [← add_mul, hab, one_mul]]
          have hLy'_eq : L y' = c := by
            apply le_antisymm hLy'
            by_contra hlt
            push_neg at hlt
            have h1 := mul_le_mul_of_nonneg_left hLx ha
            have h2 := mul_lt_mul_of_pos_left hlt hbpos
            linarith [show a * c + b' * c = c by rw [← add_mul, hab, one_mul]]
          have hx_mem : x ∈ convexHull ℝ F := by
            rcases hx with h | ⟨_, hmem⟩
            · linarith
            · exact hmem
          have hy'_mem : y' ∈ convexHull ℝ F := by
            rcases hy' with h | ⟨_, hmem⟩
            · linarith
            · exact hmem
          exact convex_convexHull ℝ F hx_mem hy'_mem ha hb' hab
  have hyT : y ∈ T := convexHull_min hST hTconv hy
  rcases hyT with hlt | ⟨_, hmem⟩
  · linarith
  · exact hmem

private lemma convexHull_pair_cone (b u : E) {y : E} (hy : y ∈ convexHull ℝ ({b, u} : Set E)) :
    ∃ t : ℝ, 0 ≤ t ∧ y - b = t • (u - b) := by
  set C : Set E := {z : E | ∃ t : ℝ, 0 ≤ t ∧ z - b = t • (u - b)}
  have hsub : ({b, u} : Set E) ⊆ C := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨0, le_rfl, by simp⟩
    · exact ⟨1, zero_le_one, by simp⟩
  have hconv : Convex ℝ C := by
    intro x ⟨tx, htx, hxeq⟩ z ⟨tz, htz, hzeq⟩ a c ha hc hac
    refine ⟨a * tx + c * tz, by positivity, ?_⟩
    have h1 : a • x + c • z - b = a • (x - b) + c • (z - b) := by
      have hb : b = (a + c) • b := by rw [hac, one_smul]
      conv_lhs => rw [hb, add_smul]
      module
    rw [h1, hxeq, hzeq, smul_smul, smul_smul, ← add_smul]
  exact convexHull_min hsub hconv hy

private lemma convexHull_triple_cone (b u₁ u₂ : E) {y : E}
    (hy : y ∈ convexHull ℝ ({b, u₁, u₂} : Set E)) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ y - b = t₁ • (u₁ - b) + t₂ • (u₂ - b) := by
  set C : Set E := {z : E | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ z - b = t₁ • (u₁ - b) + t₂ • (u₂ - b)}
  have hsub : ({b, u₁, u₂} : Set E) ⊆ C := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have hconv : Convex ℝ C := by
    intro x ⟨tx1, tx2, htx1, htx2, hxeq⟩ z ⟨tz1, tz2, htz1, htz2, hzeq⟩ a c ha hc hac
    refine ⟨a * tx1 + c * tz1, a * tx2 + c * tz2, by positivity, by positivity, ?_⟩
    have h1 : a • x + c • z - b = a • (x - b) + c • (z - b) := by
      have hb : b = (a + c) • b := by rw [hac, one_smul]
      conv_lhs => rw [hb, add_smul]
      module
    rw [h1, hxeq, hzeq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    module
  exact convexHull_min hsub hconv hy

private lemma edgeDeg_mul_le_inner_edges (es : List (E × E)) (b e : E) (c : ℝ)
    (hne : ∀ p ∈ es, p.1 ≠ p.2)
    (hbound : ∀ p ∈ es, (b = p.1 ∨ b = p.2) →
      c ≤ @inner ℝ E _ (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) e) :
    ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * c ≤
      @inner ℝ E _ ((es.map fun p =>
        ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) e := by
  classical
  induction es with
  | nil => simp
  | cons p ps ih =>
    have hps_ne : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hps_b : ∀ q ∈ ps, (b = q.1 ∨ b = q.2) →
        c ≤ @inner ℝ E _ (((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2) e :=
      fun q hq hinc => hbound q (List.mem_cons_of_mem _ hq) hinc
    have hih := ih hps_ne hps_b
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, inner_add_left]
    by_cases hinc : b = p.1 ∨ b = p.2
    · have hp_c := hbound p (List.mem_cons_self ..) hinc
      rw [if_pos hinc]
      simp only [Nat.cast_one, one_mul]
      linarith
    · have h1 : b ≠ p.1 := fun h => hinc (Or.inl h)
      have h2 : b ≠ p.2 := fun h => hinc (Or.inr h)
      rw [if_neg hinc, if_neg h2, if_neg h1]
      simp only [Nat.cast_zero, zero_mul, sub_self, zero_smul, inner_zero_left, zero_add]
      exact hih

private lemma edge_inner_ge_of_pair {b u y : E} (hub : u ≠ b) (hyb : y ≠ b)
    (hy : y ∈ convexHull ℝ ({b, u} : Set E)) :
    (1 : ℝ) ≤ @inner ℝ E _ (direction y b) (direction u b) := by
  obtain ⟨t, ht0, hyeq⟩ := convexHull_pair_cone b u hy
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with hlt | rfl
    · exact hlt
    · exfalso; apply hyb; rw [zero_smul] at hyeq; exact sub_eq_zero.mp hyeq
  have hby : b - y = t • (b - u) := by
    have : b - y = -(y - b) := by abel
    rw [this, hyeq]; module
  have hnorm_bu : 0 < ‖b - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hub.symm)
  have hnorm_by : ‖b - y‖ = t * ‖b - u‖ := by
    rw [hby, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hdir : direction y b = direction u b := by
    simp only [direction]
    rw [hnorm_by, hby, smul_smul, mul_inv_rev]
    congr 1
    field_simp [ne_of_gt htpos, ne_of_gt hnorm_bu]
  rw [hdir, real_inner_self_eq_norm_sq, direction_norm_eq_one hub]
  norm_num

private lemma edge_inner_ge_of_triple {b u₁ u₂ y : E} (hu₁b : u₁ ≠ b) (hu₂b : u₂ ≠ b) (hyb : y ≠ b)
    (hy : y ∈ convexHull ℝ ({b, u₁, u₂} : Set E))
    (hc_nn : 0 ≤ 1 + @inner ℝ E _ (direction u₁ b) (direction u₂ b)) :
    1 + @inner ℝ E _ (direction u₁ b) (direction u₂ b) ≤
      @inner ℝ E _ (direction y b) (direction u₁ b + direction u₂ b) := by
  set v₁ := direction u₁ b
  set v₂ := direction u₂ b
  set c := 1 + @inner ℝ E _ v₁ v₂
  obtain ⟨t₁, t₂, ht₁, ht₂, hyeq⟩ := convexHull_triple_cone b u₁ u₂ hy
  have hby : b - y = t₁ • (b - u₁) + t₂ • (b - u₂) := by
    have : b - y = -(y - b) := by abel
    rw [this, hyeq]; module
  have hd_pos : 0 < ‖b - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyb.symm)
  set α : ℝ := ‖b - y‖⁻¹ * (t₁ * ‖b - u₁‖)
  set β : ℝ := ‖b - y‖⁻¹ * (t₂ * ‖b - u₂‖)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hdir : direction y b = α • v₁ + β • v₂ := by
    simp only [direction, α, β, v₁, v₂]
    rw [hby, smul_add, smul_smul, smul_smul]
    have h1 : ‖b - u₁‖ • (‖b - u₁‖⁻¹ • (b - u₁)) = b - u₁ := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu₁b.symm)), one_smul]
    have h2 : ‖b - u₂‖ • (‖b - u₂‖⁻¹ • (b - u₂)) = b - u₂ := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu₂b.symm)), one_smul]
    simp only [smul_smul, mul_assoc]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu₁b.symm)),
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu₂b.symm)),
        mul_one, mul_one]
  have hv₁ : ‖v₁‖ = 1 := direction_norm_eq_one hu₁b
  have hv₂ : ‖v₂‖ = 1 := direction_norm_eq_one hu₂b
  have hαβ : 1 ≤ α + β := by
    calc (1 : ℝ) = ‖direction y b‖ := (direction_norm_eq_one hyb).symm
      _ = ‖α • v₁ + β • v₂‖ := by rw [hdir]
      _ ≤ ‖α • v₁‖ + ‖β • v₂‖ := norm_add_le _ _
      _ = α * 1 + β * 1 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hα, abs_of_nonneg hβ, hv₁, hv₂]
      _ = α + β := by ring
  have hiv1 : @inner ℝ E _ v₁ (v₁ + v₂) = c := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hv₁]
    simp [c]
  have hiv2 : @inner ℝ E _ v₂ (v₁ + v₂) = c := by
    rw [inner_add_right, real_inner_comm v₁ v₂, real_inner_self_eq_norm_sq, hv₂]
    simp [c]; ring
  rw [hdir, inner_add_left, real_inner_smul_left, real_inner_smul_left, hiv1, hiv2]
  nlinarith

end Mo364543H1

open Mo364543H1 in
theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1.H1 := by
  classical
  intro γ γ' hγ hγ' hgen _ hge6 hforce hch _ i hi hdeg3 ⟨k, hk, hgk, L, hL_le, hL_adj, hL_lt⟩ _
  set b := γ'[i + 1]
  have hnd : γ.Nodup := hgen.1
  have hforce_b : force γ b =
      (if h0 : 0 < k then direction (γ[k - 1]'(by omega)) b else 0) +
      (if h1 : k + 1 < γ.length then direction (γ[k + 1]'h1) b else 0) := by
    rw [← hgk]
    exact force_nodup_at hnd hk
  have hL_force_γ : L (force γ b) = 0 := by
    rw [hforce_b, map_add]
    have hL1 : L (if h0 : 0 < k then direction (γ[k - 1]'(by omega)) b else 0) = 0 := by
      split_ifs with h0
      · simp only [direction, map_smul, map_sub, smul_eq_mul]
        have heq := hL_adj (k - 1) (by omega) (Or.inl (by omega))
        rw [heq, sub_self, mul_zero]
      · simp
    have hL2 : L (if h1 : k + 1 < γ.length then direction (γ[k + 1]'h1) b else 0) = 0 := by
      split_ifs with h1
      · simp only [direction, map_smul, map_sub, smul_eq_mul]
        have heq := hL_adj (k + 1) h1 (Or.inr rfl)
        rw [heq, sub_self, mul_zero]
      · simp
    rw [hL1, hL2, add_zero]
  have hL_force_γ' : L (force γ' b) = 0 := by
    rw [← hforce]; exact hL_force_γ
  have hL_ch : ∀ x ∈ convexHull ℝ {y : E | y ∈ γ}, L x ≤ L b := by
    have hconv : Convex ℝ {x : E | L x ≤ L b} := by
      intro x hx y hy a c ha hc hac
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      have h1 := mul_le_mul_of_nonneg_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy hc
      linarith [show a * L b + c * L b = L b by rw [← add_mul, hac, one_mul]]
    exact convexHull_min (fun y hy => hL_le y hy) hconv
  have hL_γ' : ∀ x ∈ γ', L x ≤ L b := fun x hx => hL_ch x (hch x hx)
  set es := γ'.zip γ'.tail
  have hne_es : ∀ p ∈ es, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' hp
  have hL_sum_zero : (es.map fun p =>
      L (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2)).sum = 0 := by
    have h1 := map_list_sum_linear L (es.map fun p =>
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2)
    rw [List.map_map] at h1
    simpa only [force, Function.comp_def, es] using h1.symm.trans hL_force_γ'
  have hL_term_nn : ∀ p ∈ es,
      0 ≤ L (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) := by
    intro p hp
    have hmem := mem_of_mem_zip_tail hp
    have hne := hne_es p hp
    have h1 := hL_γ' p.1 hmem.1
    have h2 := hL_γ' p.2 hmem.2
    have hpos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    by_cases hp2 : b = p.2
    · have hp1 : b ≠ p.1 := fun h => hne (h.symm.trans hp2)
      rw [if_pos hp2, if_neg hp1]
      simp only [sub_zero, one_smul, direction, map_smul, map_sub, smul_eq_mul, ← hp2]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt (by rwa [hp2]))) (by linarith)
    · by_cases hp1 : b = p.1
      · rw [if_neg hp2, if_pos hp1]
        simp only [zero_sub, neg_smul, one_smul, map_neg, direction, map_smul, map_sub, smul_eq_mul, ← hp1]
        have : 0 ≤ ‖p.2 - b‖⁻¹ * (L b - L p.2) :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt (by rwa [← hp1] at hpos))) (by linarith)
        linarith
      · rw [if_neg hp2, if_neg hp1]
        simp
  have hL_nbr_eq : ∀ p ∈ es, (b = p.1 → L p.2 = L b) ∧ (b = p.2 → L p.1 = L b) := by
    intro p hp
    have hne := hne_es p hp
    have hpos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hzero : L (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) = 0 := by
      apply eq_zero_of_mem_of_sum_eq_zero _ hL_sum_zero (List.mem_map.mpr ⟨p, hp, rfl⟩)
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      exact hL_term_nn q hq
    constructor
    · intro hp1
      have hp2 : b ≠ p.2 := fun h => hne (hp1.symm.trans h)
      rw [if_neg hp2, if_pos hp1] at hzero
      simp only [zero_sub, neg_smul, one_smul, map_neg, direction, map_smul, map_sub, smul_eq_mul] at hzero
      have hsub0 : L p.2 - L p.1 = 0 := by
        have hmul0 : ‖p.2 - p.1‖⁻¹ * (L p.2 - L p.1) = 0 := neg_eq_zero.mp hzero
        exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero (ne_of_gt hpos))
      rw [← hp1] at hsub0
      linarith
    · intro hp2
      have hp1 : b ≠ p.1 := fun h => hne (h.symm.trans hp2)
      rw [if_pos hp2, if_neg hp1] at hzero
      simp only [sub_zero, one_smul, direction, map_smul, map_sub, smul_eq_mul] at hzero
      have hsub0 : L p.2 - L p.1 = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (ne_of_gt hpos))
      rw [← hp2] at hsub0
      linarith
  have hdeg3_real : (3 : ℝ) ≤ ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) := by
    exact_mod_cast hdeg3
  by_cases h0 : 0 < k
  · by_cases h1 : k + 1 < γ.length
    · -- Interior vertex case: 0 < k ∧ k + 1 < γ.length
      set u₁ := γ[k - 1]'(by omega)
      set u₂ := γ[k + 1]'h1
      have hu₁b : u₁ ≠ b := by
        rw [← hgk]
        exact fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          omega
      have hu₂b : u₂ ≠ b := by
        rw [← hgk]
        exact fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          omega
      have hu₁u₂ : u₁ ≠ u₂ := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h
        omega
      set v₁ := direction u₁ b
      set v₂ := direction u₂ b
      set c := 1 + @inner ℝ E _ v₁ v₂
      have hv12_ne : v₁ + v₂ ≠ 0 := by
        intro hsum0
        have hcol := collinear_of_direction_add_eq_zero hu₁b hu₂b hsum0
        have hu₁_mem : u₁ ∈ γ := List.getElem_mem _
        have hb_mem : b ∈ γ := hgk ▸ List.getElem_mem hk
        have hu₂_mem : u₂ ∈ γ := List.getElem_mem _
        exact hgen.2.1 u₁ hu₁_mem b hb_mem u₂ hu₂_mem hu₁b hu₁u₂ hu₂b.symm hcol
      have hnorm_sq : ‖v₁ + v₂‖ ^ 2 = 2 * c := by
        rw [norm_add_sq_real v₁ v₂, direction_norm_eq_one hu₁b, direction_norm_eq_one hu₂b]
        ring
      have hc_pos : 0 < c := by
        have hpos : 0 < ‖v₁ + v₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv12_ne)
        linarith
      have hface_mem : ∀ x ∈ γ', L x = L b → x ∈ convexHull ℝ ({b, u₁, u₂} : Set E) := by
        intro x hx hLx
        apply mem_convexHull_face L (L b) hL_le _ (hch x hx) hLx
        intro y hy hLy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        by_cases hjk : j = k
        · subst hjk; simp [hgk]
        · by_cases hj1 : j + 1 = k
          · have hjeq : j = k - 1 := by omega
            subst hjeq; simp [u₁]
          · by_cases hj2 : k + 1 = j
            · subst hj2; simp [u₂]
            · exfalso; linarith [hL_lt j hj hjk hj1 hj2]
      have hbound : ∀ p ∈ es, (b = p.1 ∨ b = p.2) →
          c ≤ @inner ℝ E _ (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2)
            (v₁ + v₂) := by
        intro p hp hinc
        have hmem := mem_of_mem_zip_tail hp
        have hne := hne_es p hp
        rcases hinc with hp1 | hp2
        · have hp2 : b ≠ p.2 := fun h => hne (hp1.symm.trans h)
          rw [if_neg hp2, if_pos hp1]
          simp only [zero_sub, neg_smul, one_smul, ← hp1, ← direction_swap b p.2]
          exact edge_inner_ge_of_triple hu₁b hu₂b hp2.symm
            (hface_mem p.2 hmem.2 ((hL_nbr_eq p hp).1 hp1)) (le_of_lt hc_pos)
        · have hp1 : b ≠ p.1 := fun h => hne (h.symm.trans hp2)
          rw [if_pos hp2, if_neg hp1]
          simp only [sub_zero, one_smul, ← hp2]
          exact edge_inner_ge_of_triple hu₁b hu₂b hp1.symm
            (hface_mem p.1 hmem.1 ((hL_nbr_eq p hp).2 hp2)) (le_of_lt hc_pos)
      have hge := edgeDeg_mul_le_inner_edges es b (v₁ + v₂) c hne_es hbound
      have hinner_eq : @inner ℝ E _ (force γ' b) (v₁ + v₂) = 2 * c := by
        rw [← hforce, hforce_b, dif_pos h0, dif_pos h1, real_inner_self_eq_norm_sq, hnorm_sq]
      change ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * c ≤
        @inner ℝ E _ (force γ' b) (v₁ + v₂) at hge
      rw [hinner_eq] at hge
      nlinarith
    · -- Right endpoint case: 0 < k ∧ k + 1 = γ.length
      set u := γ[k - 1]'(by omega)
      have hub : u ≠ b := by
        rw [← hgk]
        exact fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          omega
      set v := direction u b
      have hface_mem : ∀ x ∈ γ', L x = L b → x ∈ convexHull ℝ ({b, u} : Set E) := by
        intro x hx hLx
        apply mem_convexHull_face L (L b) hL_le _ (hch x hx) hLx
        intro y hy hLy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        by_cases hjk : j = k
        · subst hjk; simp [hgk]
        · by_cases hj1 : j + 1 = k
          · have hjeq : j = k - 1 := by omega
            subst hjeq; simp [u]
          · have hj2 : k + 1 ≠ j := by omega
            exfalso; linarith [hL_lt j hj hjk hj1 hj2]
      have hbound : ∀ p ∈ es, (b = p.1 ∨ b = p.2) →
          (1 : ℝ) ≤ @inner ℝ E _ (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) v := by
        intro p hp hinc
        have hmem := mem_of_mem_zip_tail hp
        have hne := hne_es p hp
        rcases hinc with hp1 | hp2
        · have hp2 : b ≠ p.2 := fun h => hne (hp1.symm.trans h)
          rw [if_neg hp2, if_pos hp1]
          simp only [zero_sub, neg_smul, one_smul, ← hp1, ← direction_swap b p.2]
          exact edge_inner_ge_of_pair hub hp2.symm (hface_mem p.2 hmem.2 ((hL_nbr_eq p hp).1 hp1))
        · have hp1 : b ≠ p.1 := fun h => hne (h.symm.trans hp2)
          rw [if_pos hp2, if_neg hp1]
          simp only [sub_zero, one_smul, ← hp2]
          exact edge_inner_ge_of_pair hub hp1.symm (hface_mem p.1 hmem.1 ((hL_nbr_eq p hp).2 hp2))
      have hge := edgeDeg_mul_le_inner_edges es b v 1 hne_es hbound
      have hinner_eq : @inner ℝ E _ (force γ' b) v = 1 := by
        rw [← hforce, hforce_b, dif_pos h0, dif_neg h1, add_zero, real_inner_self_eq_norm_sq,
          direction_norm_eq_one hub]
        norm_num
      change ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * 1 ≤
        @inner ℝ E _ (force γ' b) v at hge
      rw [hinner_eq] at hge
      linarith
  · -- Left endpoint case: k = 0
    have hk0 : k = 0 := by omega
    have h1 : k + 1 < γ.length := by omega
    set u := γ[k + 1]'h1
    have hub : u ≠ b := by
      rw [← hgk]
      exact fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h
        omega
    set v := direction u b
    have hface_mem : ∀ x ∈ γ', L x = L b → x ∈ convexHull ℝ ({b, u} : Set E) := by
      intro x hx hLx
      apply mem_convexHull_face L (L b) hL_le _ (hch x hx) hLx
      intro y hy hLy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      by_cases hjk : j = k
      · subst hjk; simp [hgk]
      · by_cases hj2 : k + 1 = j
        · subst hj2; simp [u]
        · have hj1 : j + 1 ≠ k := by omega
          exfalso; linarith [hL_lt j hj hjk hj1 hj2]
    have hbound : ∀ p ∈ es, (b = p.1 ∨ b = p.2) →
        (1 : ℝ) ≤ @inner ℝ E _ (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) v := by
      intro p hp hinc
      have hmem := mem_of_mem_zip_tail hp
      have hne := hne_es p hp
      rcases hinc with hp1 | hp2
      · have hp2 : b ≠ p.2 := fun h => hne (hp1.symm.trans h)
        rw [if_neg hp2, if_pos hp1]
        simp only [zero_sub, neg_smul, one_smul, ← hp1, ← direction_swap b p.2]
        exact edge_inner_ge_of_pair hub hp2.symm (hface_mem p.2 hmem.2 ((hL_nbr_eq p hp).1 hp1))
      · have hp1 : b ≠ p.1 := fun h => hne (h.symm.trans hp2)
        rw [if_pos hp2, if_neg hp1]
        simp only [sub_zero, one_smul, ← hp2]
        exact edge_inner_ge_of_pair hub hp1.symm (hface_mem p.1 hmem.1 ((hL_nbr_eq p hp).2 hp2))
    have hge := edgeDeg_mul_le_inner_edges es b v 1 hne_es hbound
    have hinner_eq : @inner ℝ E _ (force γ' b) v = 1 := by
      rw [← hforce, hforce_b, dif_neg h0, dif_pos h1, zero_add, real_inner_self_eq_norm_sq,
        direction_norm_eq_one hub]
      norm_num
    change ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * 1 ≤
      @inner ℝ E _ (force γ' b) v at hge
    rw [hinner_eq] at hge
    linarith
