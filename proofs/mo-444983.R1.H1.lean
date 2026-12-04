import OMAReductions.R_mo_444983_R1

namespace OMA.P_mo_444983_R1_H1

open Finset

noncomputable section

def downChain (μ : YoungDiagram) (k : ℕ) : Set (Fin (k + 1) → YoungDiagram) :=
  {c | c 0 = μ ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card + 1}

def gFun (μ : YoungDiagram) (k : ℕ) : ℕ := (downChain μ k).ncard

def upChain (μ : YoungDiagram) (k : ℕ) : Set (Fin (k + 1) → YoungDiagram) :=
  {c | c 0 = μ ∧ ∀ i : Fin k,
    c i.castSucc ≤ c i.succ ∧ (c i.succ).cells.card = (c i.castSucc).cells.card + 1}

lemma downChain_anti {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ downChain μ k) : ∀ j₁ j₂ : Fin (k + 1), j₁ ≤ j₂ → c j₂ ≤ c j₁ := by
  intro j₁ j₂ hle
  obtain ⟨_, hstep⟩ := hc
  have hrec : ∀ d : ℕ, ∀ j₁ : Fin (k + 1), j₁.val + d ≤ k →
      (h : j₁.val + d < k + 1) → c ⟨j₁.val + d, h⟩ ≤ c j₁ := by
    intro d
    induction d with
    | zero =>
      intro j₁ _ h
      have heq : (⟨j₁.val + 0, h⟩ : Fin (k + 1)) = j₁ := Fin.ext (by simp)
      rw [heq]
    | succ d ih =>
      intro j₁ hj h
      have hprev := ih j₁ (by omega) (by omega)
      let idx : Fin k := ⟨j₁.val + d, by omega⟩
      have hst := (hstep idx).1
      have h1 : idx.succ = ⟨j₁.val + (d + 1), h⟩ := Fin.ext rfl
      have h2 : idx.castSucc = ⟨j₁.val + d, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hst
      exact hst.trans hprev
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j₁.val ≤ j₂.val from hle)
  have hd_le : j₁.val + d ≤ k := by have := j₂.isLt; omega
  have heq : (⟨j₁.val + d, by omega⟩ : Fin (k + 1)) = j₂ := Fin.ext hd.symm
  rw [← heq]
  exact hrec d j₁ hd_le (by omega)

lemma downChain_finite (μ : YoungDiagram) (k : ℕ) : (downChain μ k).Finite := by
  classical
  let toSub : (Fin (k + 1) → YoungDiagram) → (Fin (k + 1) → μ.cells.powerset) :=
    fun c j => if h : (c j).cells ⊆ μ.cells then ⟨(c j).cells, Finset.mem_powerset.mpr h⟩
      else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hmap : Set.MapsTo toSub (downChain μ k) Set.univ := fun _ _ => Set.mem_univ _
  have hinj : Set.InjOn toSub (downChain μ k) := by
    intro c₁ hc₁ c₂ hc₂ heq
    funext j
    have h1 : (c₁ j).cells ⊆ μ.cells :=
      YoungDiagram.cells_subset_iff.mpr (hc₁.1 ▸ downChain_anti hc₁ 0 j (Fin.zero_le _))
    have h2 : (c₂ j).cells ⊆ μ.cells :=
      YoungDiagram.cells_subset_iff.mpr (hc₂.1 ▸ downChain_anti hc₂ 0 j (Fin.zero_le _))
    have hj := congrFun heq j
    simp only [toSub, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hj
    ext p
    rw [hj]
  exact Set.Finite.of_injOn hmap hinj Set.finite_univ

lemma downChain_card {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ downChain μ k) : ∀ j : Fin (k + 1), (c j).cells.card + j.val = μ.cells.card := by
  intro j
  have hrec : ∀ m : ℕ, (hm : m < k + 1) → (c ⟨m, hm⟩).cells.card + m = μ.cells.card := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, hc.1, add_zero]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let i : Fin k := ⟨m, by omega⟩
      have hstep := (hc.2 i).2
      have h1 : i.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      have h2 : i.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hstep
      omega
  simpa using hrec j.val j.isLt

lemma gFun_zero (μ : YoungDiagram) : gFun μ 0 = 1 := by
  have heq : downChain μ 0 = {fun _ => μ} := by
    ext c
    simp only [downChain, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hc
      funext j
      fin_cases j
      exact hc.1
    · rintro rfl
      exact ⟨rfl, fun i => i.elim0⟩
  unfold gFun
  rw [heq, Set.ncard_singleton]

lemma gFun_eq_zero_of_lt {μ : YoungDiagram} {k : ℕ} (hk : μ.cells.card < k) :
    gFun μ k = 0 := by
  have hempty : downChain μ k = ∅ := by
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc
    have hlast := downChain_card hc (Fin.last k)
    simp only [Fin.val_last] at hlast
    omega
  unfold gFun
  rw [hempty, Set.ncard_empty]

def eraseOuter (μ : YoungDiagram) (i j : ℕ)
    (hi : (i + 1, j) ∉ μ) (hj : (i, j + 1) ∉ μ) : YoungDiagram where
  cells := μ.cells.erase (i, j)
  isLowerSet := by
    intro p q hle hx
    rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
    refine ⟨?_, μ.up_left_mem hle.1 hle.2 hx.2⟩
    intro hEq
    have hp1 : i ≤ p.1 := by have h := hle.1; rw [hEq] at h; exact h
    have hp2 : j ≤ p.2 := by have h := hle.2; rw [hEq] at h; exact h
    have hlt : i < p.1 ∨ j < p.2 := by
      by_contra hnot
      push Not at hnot
      exact hx.1 (Prod.ext (by omega) (by omega))
    rcases hlt with h1 | h2
    · exact hi (μ.up_left_mem h1 hp2 hx.2)
    · exact hj (μ.up_left_mem hp1 h2 hx.2)

lemma exists_downChain_self (n : ℕ) :
    ∀ μ : YoungDiagram, μ.cells.card = n → (downChain μ n).Nonempty := by
  induction n with
  | zero =>
    intro μ hμ
    refine ⟨fun _ => μ, rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro μ hμ
    have h00 : (0, 0) ∈ μ := by
      obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp (by omega : 0 < μ.cells.card)
      exact μ.up_left_mem (Nat.zero_le x) (Nat.zero_le y) hxy
    let r := μ.colLen 0
    have hr : 1 ≤ r := YoungDiagram.mem_iff_lt_colLen.mp h00
    let c' := μ.rowLen (r - 1)
    have hmem1 : (r - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r - 1 < r)
    have hc' : 1 ≤ c' := YoungDiagram.mem_iff_lt_rowLen.mp hmem1
    have h1 : (r - 1, c' - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : c' - 1 < c')
    have hr_not : (r, 0) ∉ μ := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hi : (r - 1 + 1, c' - 1) ∉ μ := by
      intro hmem
      have h0 := μ.up_left_mem le_rfl (Nat.zero_le _) hmem
      rw [Nat.sub_add_cancel hr] at h0
      exact hr_not h0
    have hj : (r - 1, c' - 1 + 1) ∉ μ := by
      rw [Nat.sub_add_cancel hc', YoungDiagram.mem_iff_lt_rowLen]; omega
    let lam := eraseOuter μ (r - 1) (c' - 1) hi hj
    have hlam_card : lam.cells.card = n := by
      have hsub := Finset.card_erase_add_one h1
      change lam.cells.card + 1 = μ.cells.card at hsub
      omega
    obtain ⟨d, hd⟩ := ih lam hlam_card
    refine ⟨Fin.cases μ d, ?_, ?_⟩
    · simp
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, hd.1]
        refine ⟨fun _ hx => Finset.erase_subset _ _ hx, ?_⟩
        omega
      | succ j =>
        simp only [Fin.castSucc_succ, Fin.cases_succ]
        exact hd.2 j

lemma gFun_self_pos (μ : YoungDiagram) : 0 < gFun μ μ.cells.card :=
  (exists_downChain_self μ.cells.card μ rfl).ncard_pos (downChain_finite μ μ.cells.card)

def rect (r c : ℕ) : YoungDiagram where
  cells := Finset.range r ×ˢ Finset.range c
  isLowerSet := by
    intro a b hle hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨lt_of_le_of_lt hle.1 hmem.1, lt_of_le_of_lt hle.2 hmem.2⟩

lemma mem_rect {r c i j : ℕ} : (i, j) ∈ rect r c ↔ i < r ∧ j < c := by
  change (i, j) ∈ (rect r c).cells ↔ i < r ∧ j < c
  simp [rect]

lemma cell_lt_card {μ : YoungDiagram} {x y : ℕ} (h : (x, y) ∈ μ) :
    x < μ.cells.card ∧ y < μ.cells.card := by
  have hrow : Finset.range (x + 1) ×ˢ {0} ⊆ μ.cells := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hab
    rcases hab with ⟨ha, rfl⟩
    rw [YoungDiagram.mem_cells]
    exact μ.up_left_mem (by omega) (Nat.zero_le _) h
  have hcol : {0} ×ˢ Finset.range (y + 1) ⊆ μ.cells := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hab
    rcases hab with ⟨rfl, hb⟩
    rw [YoungDiagram.mem_cells]
    exact μ.up_left_mem (Nat.zero_le _) (by omega) h
  have hc1 := Finset.card_le_card hrow
  have hc2 := Finset.card_le_card hcol
  simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one, one_mul] at hc1 hc2
  omega

lemma le_rect_of_card_le {μ : YoungDiagram} {B : ℕ} (hB : μ.cells.card ≤ B) :
    μ ≤ rect B B := by
  intro ⟨x, y⟩ hxy
  rw [mem_rect]
  have hlt := cell_lt_card hxy
  omega

lemma upChain_card {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ upChain μ k) : ∀ j : Fin (k + 1), (c j).cells.card = μ.cells.card + j.val := by
  intro j
  have hrec : ∀ m : ℕ, (hm : m < k + 1) → (c ⟨m, hm⟩).cells.card = μ.cells.card + m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, hc.1, add_zero]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let i : Fin k := ⟨m, by omega⟩
      have hstep := (hc.2 i).2
      have h1 : i.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      have h2 : i.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hstep
      omega
  simpa using hrec j.val j.isLt

lemma upChain_finite (μ : YoungDiagram) (k : ℕ) : (upChain μ k).Finite := by
  classical
  let B := μ.cells.card + k
  let toSub : (Fin (k + 1) → YoungDiagram) → (Fin (k + 1) → (rect B B).cells.powerset) :=
    fun c j => if h : (c j).cells ⊆ (rect B B).cells then ⟨(c j).cells, Finset.mem_powerset.mpr h⟩
      else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hmap : Set.MapsTo toSub (upChain μ k) Set.univ := fun _ _ => Set.mem_univ _
  have hinj : Set.InjOn toSub (upChain μ k) := by
    intro c₁ hc₁ c₂ hc₂ heq
    funext j
    have hsub1 : (c₁ j).cells ⊆ (rect B B).cells := by
      apply YoungDiagram.cells_subset_iff.mpr
      apply le_rect_of_card_le
      rw [upChain_card hc₁ j]
      omega
    have hsub2 : (c₂ j).cells ⊆ (rect B B).cells := by
      apply YoungDiagram.cells_subset_iff.mpr
      apply le_rect_of_card_le
      rw [upChain_card hc₂ j]
      omega
    have hj := congrFun heq j
    simp only [toSub, hsub1, hsub2, ↓reduceDIte, Subtype.mk.injEq] at hj
    ext p
    rw [hj]
  exact Set.Finite.of_injOn hmap hinj Set.finite_univ

lemma ext_zero (μ : YoungDiagram) : OMA.S_mo_444983.ext μ 0 = 1 := by
  have heq : upChain μ 0 = {fun _ => μ} := by
    ext c
    simp only [upChain, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hc
      funext j
      fin_cases j
      exact hc.1
    · rintro rfl
      exact ⟨rfl, fun i => i.elim0⟩
  change (upChain μ 0).ncard = 1
  rw [heq, Set.ncard_singleton]

def remSet (μ : YoungDiagram) : Set YoungDiagram :=
  {lam | lam ≤ μ ∧ μ.cells.card = lam.cells.card + 1}

lemma remSet_finite (μ : YoungDiagram) : (remSet μ).Finite := by
  classical
  let toSub : YoungDiagram → μ.cells.powerset :=
    fun lam => if h : lam.cells ⊆ μ.cells then ⟨lam.cells, Finset.mem_powerset.mpr h⟩
      else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hmap : Set.MapsTo toSub (remSet μ) Set.univ := fun _ _ => Set.mem_univ _
  have hinj : Set.InjOn toSub (remSet μ) := by
    intro a ha b hb heq
    have ha' : a.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr ha.1
    have hb' : b.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hb.1
    simp only [toSub, ha', hb', ↓reduceDIte, Subtype.mk.injEq] at heq
    ext p
    rw [heq]
  exact Set.Finite.of_injOn hmap hinj Set.finite_univ

def remSuccs (μ : YoungDiagram) : Finset YoungDiagram := (remSet_finite μ).toFinset

lemma mem_remSuccs {μ lam : YoungDiagram} :
    lam ∈ remSuccs μ ↔ lam ≤ μ ∧ μ.cells.card = lam.cells.card + 1 :=
  Set.Finite.mem_toFinset _

def addSet (μ : YoungDiagram) : Set YoungDiagram :=
  {nu | μ ≤ nu ∧ nu.cells.card = μ.cells.card + 1}

lemma addSet_finite (μ : YoungDiagram) : (addSet μ).Finite := by
  classical
  let B := μ.cells.card + 1
  let toSub : YoungDiagram → (rect B B).cells.powerset :=
    fun nu => if h : nu.cells ⊆ (rect B B).cells then ⟨nu.cells, Finset.mem_powerset.mpr h⟩
      else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hmap : Set.MapsTo toSub (addSet μ) Set.univ := fun _ _ => Set.mem_univ _
  have hinj : Set.InjOn toSub (addSet μ) := by
    intro a ha b hb heq
    have ha' : a.cells ⊆ (rect B B).cells :=
      YoungDiagram.cells_subset_iff.mpr (le_rect_of_card_le (by have := ha.2; omega))
    have hb' : b.cells ⊆ (rect B B).cells :=
      YoungDiagram.cells_subset_iff.mpr (le_rect_of_card_le (by have := hb.2; omega))
    simp only [toSub, ha', hb', ↓reduceDIte, Subtype.mk.injEq] at heq
    ext p
    rw [heq]
  exact Set.Finite.of_injOn hmap hinj Set.finite_univ

def addSuccs (μ : YoungDiagram) : Finset YoungDiagram := (addSet_finite μ).toFinset

lemma mem_addSuccs {μ nu : YoungDiagram} :
    nu ∈ addSuccs μ ↔ μ ≤ nu ∧ nu.cells.card = μ.cells.card + 1 :=
  Set.Finite.mem_toFinset _

lemma mem_addSuccs_iff_mem_remSuccs {μ nu : YoungDiagram} :
    nu ∈ addSuccs μ ↔ μ ∈ remSuccs nu := by
  rw [mem_addSuccs, mem_remSuccs]

lemma gFun_succ (μ : YoungDiagram) (k : ℕ) :
    gFun μ (k + 1) = ∑ lam ∈ remSuccs μ, gFun lam k := by
  classical
  let S : Type := Σ lam : remSuccs μ, downChain lam.1 k
  have hequiv : downChain μ (k + 1) ≃ S :=
    { toFun := fun c =>
        ⟨⟨c.1 1, mem_remSuccs.mpr (by
          have hstep := c.2.2 0
          rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, c.2.1] at hstep
          exact hstep)⟩,
        ⟨fun j => c.1 j.succ, rfl, fun i => c.2.2 i.succ⟩⟩
      invFun := fun s =>
        ⟨Fin.cases μ s.2.1, rfl, fun i => by
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, s.2.2.1]
            exact mem_remSuccs.mp s.1.2
          | succ j =>
            simpa using s.2.2.2 j⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext j
        cases j using Fin.cases with
        | zero => exact c.2.1.symm
        | succ i => rfl
      right_inv := fun s => by
        rcases s with ⟨lam, d⟩
        have hfst_val : (Fin.cases μ d.1 : Fin (k + 2) → YoungDiagram) 1 = lam.1 := by
          simp only [← Fin.succ_zero_eq_one, Fin.cases_succ]
          exact d.2.1
        have heq_sub : ∀ {a b : remSuccs μ} (h : a = b) (x : downChain a.1 k) (y : downChain b.1 k),
            x.1 = y.1 → HEq x y := by
          intro a b h
          subst h
          intro x y hval
          exact heq_of_eq (Subtype.ext hval)
        exact Sigma.ext (Subtype.ext hfst_val)
          (heq_sub (Subtype.ext hfst_val) _ d (by funext j; rfl)) }
  have hfin : ∀ lam : remSuccs μ, Finite (downChain lam.1 k) :=
    fun lam => (downChain_finite lam.1 k).to_subtype
  have hncard : gFun μ (k + 1) = Nat.card S := by
    unfold gFun
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr hequiv
  rw [hncard, Nat.card_sigma]
  have hsum : (∑ lam : remSuccs μ, Nat.card (downChain lam.1 k)) =
      ∑ lam ∈ remSuccs μ, gFun lam k := by
    rw [← Finset.sum_coe_sort (remSuccs μ) (fun lam => gFun lam k)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    unfold gFun
    rw [Nat.card_coe_set_eq]
  exact hsum

lemma ext_succ (μ : YoungDiagram) (k : ℕ) :
    OMA.S_mo_444983.ext μ (k + 1) = ∑ nu ∈ addSuccs μ, OMA.S_mo_444983.ext nu k := by
  classical
  let S : Type := Σ nu : addSuccs μ, upChain nu.1 k
  have hequiv : upChain μ (k + 1) ≃ S :=
    { toFun := fun c =>
        ⟨⟨c.1 1, mem_addSuccs.mpr (by
          have hstep := c.2.2 0
          rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, c.2.1] at hstep
          exact hstep)⟩,
        ⟨fun j => c.1 j.succ, rfl, fun i => c.2.2 i.succ⟩⟩
      invFun := fun s =>
        ⟨Fin.cases μ s.2.1, rfl, fun i => by
          cases i using Fin.cases with
          | zero =>
            simp only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ, s.2.2.1]
            exact mem_addSuccs.mp s.1.2
          | succ j =>
            simpa using s.2.2.2 j⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext j
        cases j using Fin.cases with
        | zero => exact c.2.1.symm
        | succ i => rfl
      right_inv := fun s => by
        rcases s with ⟨nu, d⟩
        have hfst_val : (Fin.cases μ d.1 : Fin (k + 2) → YoungDiagram) 1 = nu.1 := by
          simp only [← Fin.succ_zero_eq_one, Fin.cases_succ]
          exact d.2.1
        have heq_sub : ∀ {a b : addSuccs μ} (h : a = b) (x : upChain a.1 k) (y : upChain b.1 k),
            x.1 = y.1 → HEq x y := by
          intro a b h
          subst h
          intro x y hval
          exact heq_of_eq (Subtype.ext hval)
        exact Sigma.ext (Subtype.ext hfst_val)
          (heq_sub (Subtype.ext hfst_val) _ d (by funext j; rfl)) }
  have hfin : ∀ nu : addSuccs μ, Finite (upChain nu.1 k) :=
    fun nu => (upChain_finite nu.1 k).to_subtype
  have hncard : OMA.S_mo_444983.ext μ (k + 1) = Nat.card S := by
    change (upChain μ (k + 1)).ncard = Nat.card S
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr hequiv
  rw [hncard, Nat.card_sigma]
  have hsum : (∑ nu : addSuccs μ, Nat.card (upChain nu.1 k)) =
      ∑ nu ∈ addSuccs μ, OMA.S_mo_444983.ext nu k := by
    rw [← Finset.sum_coe_sort (addSuccs μ) (fun nu => OMA.S_mo_444983.ext nu k)]
    refine Finset.sum_congr rfl fun nu _ => ?_
    change Nat.card (upChain nu.1 k) = (upChain nu.1 k).ncard
    rw [Nat.card_coe_set_eq]
  exact hsum

def insertOuter (μ : YoungDiagram) (i j : ℕ)
    (hi : ∀ i', i' < i → j < μ.rowLen i') (hj : j = μ.rowLen i) : YoungDiagram where
  cells := insert (i, j) μ.cells
  isLowerSet := by
    intro a b hle ha
    simp only [Finset.mem_coe, Finset.mem_insert] at ha ⊢
    rcases ha with rfl | haμ
    · have hb1 : b.1 ≤ i := hle.1
      have hb2 : b.2 ≤ j := hle.2
      rcases lt_or_eq_of_le hb1 with hlt1 | heq1
      · right
        rw [YoungDiagram.mem_cells]
        exact μ.up_left_mem le_rfl hb2 (YoungDiagram.mem_iff_lt_rowLen.mpr (hi b.1 hlt1))
      · rcases lt_or_eq_of_le hb2 with hlt2 | heq2
        · right
          have hb_eq : b = (i, b.2) := Prod.ext heq1 rfl
          rw [hb_eq, YoungDiagram.mem_cells]
          exact YoungDiagram.mem_iff_lt_rowLen.mpr (hj ▸ hlt2)
        · left
          exact Prod.ext heq1 heq2
    · right
      exact μ.up_left_mem hle.1 hle.2 haμ

lemma card_addSuccs_eq_remSuccs_add_one (μ : YoungDiagram) :
    (addSuccs μ).card = (remSuccs μ).card + 1 := by
  let remRows : Finset ℕ :=
    (Finset.range (μ.colLen 0)).filter (fun i => μ.rowLen (i + 1) < μ.rowLen i)
  have hrem_card : (remSuccs μ).card = remRows.card := by
    apply Finset.card_bij (fun lam hlam => by
      have hlam' := mem_remSuccs.mp hlam
      have hsub : lam.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hlam'.1
      have hdiff : (μ.cells \ lam.cells).card = 1 := by
        have ha := Finset.card_sdiff_add_card_eq_card hsub
        omega
      let p := (Finset.card_pos.mp (by omega : 0 < (μ.cells \ lam.cells).card)).choose
      exact p.1)
    · intro lam hlam
      have hlam' := mem_remSuccs.mp hlam
      have hsub : lam.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hlam'.1
      have hdiff : (μ.cells \ lam.cells).card = 1 := by
        have ha := Finset.card_sdiff_add_card_eq_card hsub
        omega
      have hne : (μ.cells \ lam.cells).Nonempty := Finset.card_pos.mp (by omega)
      let p := hne.choose
      have hp : p ∈ μ.cells \ lam.cells := hne.choose_spec
      obtain ⟨hpμ, hpnlam⟩ := Finset.mem_sdiff.mp hp
      have hp1 : p.1 < μ.colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hpμ)
      have hp2_lt : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hpμ
      have hlam_eq : μ.cells \ lam.cells = {p} := by
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
        rw [hq] at hp ⊢
        rw [Finset.mem_singleton.mp hp]
      have hnot_right : (p.1, p.2 + 1) ∉ μ := by
        intro hr
        have hmem_lam : (p.1, p.2 + 1) ∈ lam := by
          by_contra hnot
          have heq : (p.1, p.2 + 1) ∈ ({p} : Finset (ℕ × ℕ)) := hlam_eq ▸ Finset.mem_sdiff.mpr ⟨hr, hnot⟩
          have := congrArg Prod.snd (Finset.mem_singleton.mp heq)
          omega
        exact hpnlam (lam.up_left_mem le_rfl (Nat.le_succ p.2) hmem_lam)
      have hp2_eq : p.2 + 1 = μ.rowLen p.1 := by
        have hge : μ.rowLen p.1 ≤ p.2 + 1 := by
          by_contra hlt
          exact hnot_right (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        omega
      have hnot_down : (p.1 + 1, p.2) ∉ μ := by
        intro hd
        have hmem_lam : (p.1 + 1, p.2) ∈ lam := by
          by_contra hnot
          have heq : (p.1 + 1, p.2) ∈ ({p} : Finset (ℕ × ℕ)) := hlam_eq ▸ Finset.mem_sdiff.mpr ⟨hd, hnot⟩
          have := congrArg Prod.fst (Finset.mem_singleton.mp heq)
          omega
        exact hpnlam (lam.up_left_mem (Nat.le_succ p.1) le_rfl hmem_lam)
      have hrow_down : μ.rowLen (p.1 + 1) ≤ p.2 := by
        by_contra hlt
        exact hnot_down (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      have hrow_lt : μ.rowLen (p.1 + 1) < μ.rowLen p.1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1, hrow_lt⟩
    · intro lam₁ h₁ lam₂ h₂ heq
      have hf := fun lam (hlam : lam ∈ remSuccs μ) => by
        have hlam' := mem_remSuccs.mp hlam
        have hsub : lam.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hlam'.1
        have hdiff : (μ.cells \ lam.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          omega
        have hne : (μ.cells \ lam.cells).Nonempty := Finset.card_pos.mp (by omega)
        exact hne
      have hne1 := hf lam₁ h₁
      have hne2 := hf lam₂ h₂
      let p₁ := hne1.choose
      let p₂ := hne2.choose
      have hp1 := Finset.mem_sdiff.mp hne1.choose_spec
      have hp2 := Finset.mem_sdiff.mp hne2.choose_spec
      have hfst : p₁.1 = p₂.1 := heq
      have heq_snd : ∀ (lam : YoungDiagram) (hlam : lam ∈ remSuccs μ) (p : ℕ × ℕ),
          p ∈ μ.cells \ lam.cells → p.2 + 1 = μ.rowLen p.1 := by
        intro lam hlam p hp
        have hlam' := mem_remSuccs.mp hlam
        have hsub : lam.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hlam'.1
        have hdiff : (μ.cells \ lam.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          omega
        have hsing : μ.cells \ lam.cells = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
          rw [hq] at hp ⊢
          rw [Finset.mem_singleton.mp hp]
        have hp_mem := Finset.mem_sdiff.mp hp
        have hlt : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp_mem.1
        have hnot_right : (p.1, p.2 + 1) ∉ μ := by
          intro hr
          have hmem_lam : (p.1, p.2 + 1) ∈ lam := by
            by_contra hnot
            have hsing_mem : (p.1, p.2 + 1) ∈ ({p} : Finset (ℕ × ℕ)) :=
              hsing ▸ Finset.mem_sdiff.mpr ⟨hr, hnot⟩
            have := congrArg Prod.snd (Finset.mem_singleton.mp hsing_mem)
            omega
          exact hp_mem.2 (lam.up_left_mem le_rfl (by omega) hmem_lam)
        have hge : μ.rowLen p.1 ≤ p.2 + 1 := by
          by_contra hlt2
          exact hnot_right (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        omega
      have hs1 : p₁.2 + 1 = μ.rowLen p₁.1 := heq_snd lam₁ h₁ p₁ hne1.choose_spec
      have hs2 : p₂.2 + 1 = μ.rowLen p₂.1 := heq_snd lam₂ h₂ p₂ hne2.choose_spec
      have hp_eq : p₁ = p₂ := Prod.ext hfst
        (by have hlen : μ.rowLen p₁.1 = μ.rowLen p₂.1 := congrArg μ.rowLen hfst; omega)
      have hcells_eq : ∀ (lam : YoungDiagram) (hlam : lam ∈ remSuccs μ) (p : ℕ × ℕ),
          p ∈ μ.cells \ lam.cells → lam.cells = μ.cells.erase p := by
        intro lam hlam p hp
        have hlam' := mem_remSuccs.mp hlam
        have hsub : lam.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hlam'.1
        have hdiff : (μ.cells \ lam.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          omega
        have hsing : μ.cells \ lam.cells = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
          rw [hq] at hp ⊢
          rw [Finset.mem_singleton.mp hp]
        ext q
        simp only [Finset.mem_erase]
        constructor
        · intro hqlam
          refine ⟨fun hqeq => (Finset.mem_sdiff.mp hp).2 (hqeq ▸ hqlam), hsub hqlam⟩
        · rintro ⟨hqne, hqμ⟩
          by_contra hqnlam
          have : q ∈ ({p} : Finset (ℕ × ℕ)) := hsing ▸ Finset.mem_sdiff.mpr ⟨hqμ, hqnlam⟩
          exact hqne (Finset.mem_singleton.mp this)
      have hc1 := hcells_eq lam₁ h₁ p₁ hne1.choose_spec
      have hc2 := hcells_eq lam₂ h₂ p₂ hne2.choose_spec
      ext q
      rw [hc1, hc2, hp_eq]
    · intro i hi
      obtain ⟨hi_range, hi_drop⟩ := Finset.mem_filter.mp hi
      have hir : i < μ.colLen 0 := Finset.mem_range.mp hi_range
      have hi_mem0 : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hir
      have hpos_len : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hi_mem0
      let j := μ.rowLen i - 1
      have hmem_ij : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hnot_i : (i + 1, j) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen]; omega
      have hnot_j : (i, j + 1) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen]; omega
      let lam := eraseOuter μ i j hnot_i hnot_j
      have hlam_mem : lam ∈ remSuccs μ := by
        rw [mem_remSuccs]
        refine ⟨fun x hx => Finset.erase_subset _ _ hx, ?_⟩
        change μ.cells.card = (μ.cells.erase (i, j)).card + 1
        exact (Finset.card_erase_add_one hmem_ij).symm
      refine ⟨lam, hlam_mem, ?_⟩
      have hsub : lam.cells ⊆ μ.cells := Finset.erase_subset _ _
      have hdiff : (μ.cells \ lam.cells).card = 1 := by
        have ha := Finset.card_sdiff_add_card_eq_card hsub
        have hb := (mem_remSuccs.mp hlam_mem).2
        omega
      have hne : (μ.cells \ lam.cells).Nonempty := Finset.card_pos.mp (by omega)
      have hp := Finset.mem_sdiff.mp hne.choose_spec
      have hnot_mem : hne.choose ∉ μ.cells.erase (i, j) := hp.2
      rw [Finset.mem_erase, not_and] at hnot_mem
      have hEq : hne.choose = (i, j) := by
        by_contra hne_p
        exact hnot_mem hne_p hp.1
      exact congrArg Prod.fst hEq
  let addRows : Finset ℕ := insert 0 (remRows.image (· + 1))
  have hadd_card : (addSuccs μ).card = addRows.card := by
    apply Finset.card_bij (fun nu hnu => by
      have hnu' := mem_addSuccs.mp hnu
      have hsub : μ.cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hnu'.1
      have hdiff : (nu.cells \ μ.cells).card = 1 := by
        have ha := Finset.card_sdiff_add_card_eq_card hsub
        omega
      exact (Finset.card_pos.mp (by omega : 0 < (nu.cells \ μ.cells).card)).choose.1)
    · intro nu hnu
      have hnu' := mem_addSuccs.mp hnu
      have hsub : μ.cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hnu'.1
      have hdiff : (nu.cells \ μ.cells).card = 1 := by
        have ha := Finset.card_sdiff_add_card_eq_card hsub
        omega
      have hne : (nu.cells \ μ.cells).Nonempty := Finset.card_pos.mp (by omega)
      let p := hne.choose
      have hp_raw : p ∈ nu.cells \ μ.cells := hne.choose_spec
      have hp := Finset.mem_sdiff.mp hp_raw
      have hsing : nu.cells \ μ.cells = {p} := by
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
        rw [hq] at hp_raw ⊢
        rw [Finset.mem_singleton.mp hp_raw]
      rcases Nat.eq_zero_or_pos p.1 with hp0 | hppos
      · rw [hp0]
        exact Finset.mem_insert_self 0 _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        let k := p.1 - 1
        have hpk : k + 1 = p.1 := by dsimp [k]; omega
        have hk_le : k ≤ p.1 := by dsimp [k]; omega
        have hlen_lt : p.2 < μ.rowLen k := by
          have hmem_up : (k, p.2) ∈ nu := nu.up_left_mem hk_le le_rfl hp.1
          have hmem_mu : (k, p.2) ∈ μ := by
            by_contra hnot
            have hsm : (k, p.2) ∈ ({p} : Finset (ℕ × ℕ)) := hsing ▸ Finset.mem_sdiff.mpr ⟨hmem_up, hnot⟩
            have hfst : k = p.1 := congrArg Prod.fst (Finset.mem_singleton.mp hsm)
            omega
          exact YoungDiagram.mem_iff_lt_rowLen.mp hmem_mu
        have hlen_ge : μ.rowLen p.1 ≤ p.2 := by
          by_contra hlt
          exact hp.2 (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hlt))
        have hrow_lt : μ.rowLen (k + 1) < μ.rowLen k := by
          rw [hpk]
          omega
        have hkr : k < μ.colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2)
            (YoungDiagram.mem_iff_lt_rowLen.mpr hlen_lt))
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr, hrow_lt⟩, hpk⟩
    · intro nu₁ h₁ nu₂ h₂ heq
      have hf := fun nu (hnu : nu ∈ addSuccs μ) => by
        have hnu' := mem_addSuccs.mp hnu
        have hsub : μ.cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hnu'.1
        have hdiff : (nu.cells \ μ.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          omega
        exact Finset.card_pos.mp (by omega : 0 < (nu.cells \ μ.cells).card)
      have hne1 := hf nu₁ h₁
      have hne2 := hf nu₂ h₂
      let p₁ := hne1.choose
      let p₂ := hne2.choose
      have hfst : p₁.1 = p₂.1 := heq
      have heq_snd : ∀ (nu : YoungDiagram) (hnu : nu ∈ addSuccs μ) (p : ℕ × ℕ),
          p ∈ nu.cells \ μ.cells → p.2 = μ.rowLen p.1 := by
        intro nu hnu p hp
        have hnu' := mem_addSuccs.mp hnu
        have hsub : μ.cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hnu'.1
        have hdiff : (nu.cells \ μ.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          omega
        have hsing : nu.cells \ μ.cells = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
          rw [hq] at hp ⊢
          rw [Finset.mem_singleton.mp hp]
        have hp_mem := Finset.mem_sdiff.mp hp
        have hge : μ.rowLen p.1 ≤ p.2 := by
          by_contra hlt
          exact hp_mem.2 (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        have hle : p.2 ≤ μ.rowLen p.1 := by
          by_contra hlt
          have hmem_left : (p.1, μ.rowLen p.1) ∈ nu := nu.up_left_mem le_rfl (by omega) hp_mem.1
          have hnot_left : (p.1, μ.rowLen p.1) ∉ μ := by
            rw [YoungDiagram.mem_iff_lt_rowLen]; omega
          have : (p.1, μ.rowLen p.1) ∈ ({p} : Finset (ℕ × ℕ)) :=
            hsing ▸ Finset.mem_sdiff.mpr ⟨hmem_left, hnot_left⟩
          have := congrArg Prod.snd (Finset.mem_singleton.mp this)
          omega
        omega
      have hs1 : p₁.2 = μ.rowLen p₁.1 := heq_snd nu₁ h₁ p₁ hne1.choose_spec
      have hs2 : p₂.2 = μ.rowLen p₂.1 := heq_snd nu₂ h₂ p₂ hne2.choose_spec
      have hp_eq : p₁ = p₂ := Prod.ext hfst (by rw [hs1, hs2, hfst])
      have hcells_eq : ∀ (nu : YoungDiagram) (hnu : nu ∈ addSuccs μ) (p : ℕ × ℕ),
          p ∈ nu.cells \ μ.cells → nu.cells = insert p μ.cells := by
        intro nu hnu p hp
        have hnu' := mem_addSuccs.mp hnu
        have hsub : μ.cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hnu'.1
        have hdiff : (nu.cells \ μ.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          omega
        have hsing : nu.cells \ μ.cells = {p} := by
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
          rw [hq] at hp ⊢
          rw [Finset.mem_singleton.mp hp]
        have hp_mem := Finset.mem_sdiff.mp hp
        ext q
        simp only [Finset.mem_insert]
        constructor
        · intro hqnu
          by_cases hqμ : q ∈ μ.cells
          · exact Or.inr hqμ
          · left
            exact Finset.mem_singleton.mp (hsing ▸ Finset.mem_sdiff.mpr ⟨hqnu, hqμ⟩)
        · rintro (rfl | hqμ)
          · exact hp_mem.1
          · exact hsub hqμ
      have hc1 := hcells_eq nu₁ h₁ p₁ hne1.choose_spec
      have hc2 := hcells_eq nu₂ h₂ p₂ hne2.choose_spec
      ext q
      rw [hc1, hc2, hp_eq]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | himg
      · let nu := insertOuter μ 0 (μ.rowLen 0) (fun _ h => (Nat.not_lt_zero _ h).elim) rfl
        have hnot : (0, μ.rowLen 0) ∉ μ.cells := by
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
        have hnu_mem : nu ∈ addSuccs μ := by
          rw [mem_addSuccs]
          refine ⟨fun x hx => Finset.mem_insert_of_mem hx, ?_⟩
          change (insert (0, μ.rowLen 0) μ.cells).card = μ.cells.card + 1
          exact Finset.card_insert_of_notMem hnot
        refine ⟨nu, hnu_mem, ?_⟩
        have hsub : μ.cells ⊆ nu.cells := Finset.subset_insert _ _
        have hdiff : (nu.cells \ μ.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          have hb := (mem_addSuccs.mp hnu_mem).2
          omega
        have hne : (nu.cells \ μ.cells).Nonempty := Finset.card_pos.mp (by omega)
        have hp := Finset.mem_sdiff.mp hne.choose_spec
        rcases Finset.mem_insert.mp hp.1 with hEq | hμ
        · exact congrArg Prod.fst hEq
        · exact (hp.2 hμ).elim
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp himg
        have hk_drop := (Finset.mem_filter.mp hk).2
        have hi_lt : ∀ i', i' < k + 1 → μ.rowLen (k + 1) < μ.rowLen i' := by
          intro i' hi'
          have hanti := μ.rowLen_anti i' k (by omega)
          omega
        let nu := insertOuter μ (k + 1) (μ.rowLen (k + 1)) hi_lt rfl
        have hnot : (k + 1, μ.rowLen (k + 1)) ∉ μ.cells := by
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega
        have hnu_mem : nu ∈ addSuccs μ := by
          rw [mem_addSuccs]
          refine ⟨fun x hx => Finset.mem_insert_of_mem hx, ?_⟩
          change (insert (k + 1, μ.rowLen (k + 1)) μ.cells).card = μ.cells.card + 1
          exact Finset.card_insert_of_notMem hnot
        refine ⟨nu, hnu_mem, ?_⟩
        have hsub : μ.cells ⊆ nu.cells := Finset.subset_insert _ _
        have hdiff : (nu.cells \ μ.cells).card = 1 := by
          have ha := Finset.card_sdiff_add_card_eq_card hsub
          have hb := (mem_addSuccs.mp hnu_mem).2
          omega
        have hne : (nu.cells \ μ.cells).Nonempty := Finset.card_pos.mp (by omega)
        have hp := Finset.mem_sdiff.mp hne.choose_spec
        rcases Finset.mem_insert.mp hp.1 with hEq | hμ
        · exact congrArg Prod.fst hEq
        · exact (hp.2 hμ).elim
  have hzero : 0 ∉ remRows.image (· + 1) := by
    intro hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    omega
  rw [hadd_card, hrem_card]
  dsimp [addRows]
  rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ (fun a b h => by omega)]

lemma sup_eq_of_add_rem {μ nu lam : YoungDiagram}
    (hnu : nu ∈ addSuccs μ) (hlam_rem : lam ∈ remSuccs nu) (hlam_ne : lam ≠ μ) : μ ⊔ lam = nu := by
  have hnu' := mem_addSuccs.mp hnu
  have hlam' := mem_remSuccs.mp hlam_rem
  have hle_sup : μ ⊔ lam ≤ nu := sup_le hnu'.1 hlam'.1
  have hsub : μ.cells ⊆ (μ ⊔ lam).cells := YoungDiagram.cells_subset_iff.mpr le_sup_left
  have hsub2 : (μ ⊔ lam).cells ⊆ nu.cells := YoungDiagram.cells_subset_iff.mpr hle_sup
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_le_card hsub2
  rcases (by omega : (μ ⊔ lam).cells.card = μ.cells.card ∨ (μ ⊔ lam).cells.card = nu.cells.card) with
    hcμ | hcnu
  · exfalso
    have hμ_eq : μ = μ ⊔ lam := by
      have := Finset.eq_of_subset_of_card_le hsub (by omega)
      ext q; rw [this]
    have hlam_le_μ : lam ≤ μ := hμ_eq ▸ le_sup_right
    have hlam_eq_μ : lam = μ := by
      have := Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hlam_le_μ)
        (by omega)
      ext q; rw [this]
    exact hlam_ne hlam_eq_μ
  · have := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    ext q; rw [this]

lemma inf_eq_of_rem_add {μ lam nu : YoungDiagram}
    (hlam : lam ∈ remSuccs μ) (hnu_add : nu ∈ addSuccs lam) (hnu_ne : nu ≠ μ) : μ ⊓ nu = lam := by
  have hlam' := mem_remSuccs.mp hlam
  have hnu' := mem_addSuccs.mp hnu_add
  have hle_inf : lam ≤ μ ⊓ nu := le_inf hlam'.1 hnu'.1
  have hsub1 : lam.cells ⊆ (μ ⊓ nu).cells := YoungDiagram.cells_subset_iff.mpr hle_inf
  have hsub2 : (μ ⊓ nu).cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr inf_le_left
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  rcases (by omega : (μ ⊓ nu).cells.card = lam.cells.card ∨ (μ ⊓ nu).cells.card = μ.cells.card) with
    hclam | hcμ
  · have := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    ext q; rw [this]
  · exfalso
    have h_eq : μ ⊓ nu = μ := by
      have := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      ext q; rw [this]
    have hμ_le_nu : μ ≤ nu := h_eq ▸ inf_le_right
    have hμ_eq_nu : μ = nu := by
      have := Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hμ_le_nu)
        (by omega)
      ext q; rw [this]
    exact hnu_ne hμ_eq_nu.symm

lemma swap_identity (μ : YoungDiagram) (F : YoungDiagram → ℕ) :
    ∑ nu ∈ addSuccs μ, ∑ lam ∈ remSuccs nu, F lam =
      (∑ lam ∈ remSuccs μ, ∑ nu ∈ addSuccs lam, F nu) + F μ := by
  classical
  have hlhs : ∀ nu ∈ addSuccs μ, ∑ lam ∈ remSuccs nu, F lam =
      F μ + ∑ lam ∈ (remSuccs nu).erase μ, F lam := by
    intro nu hnu
    exact (Finset.add_sum_erase (remSuccs nu) F (mem_addSuccs_iff_mem_remSuccs.mp hnu)).symm
  have hrhs : ∀ lam ∈ remSuccs μ, ∑ nu ∈ addSuccs lam, F nu =
      F μ + ∑ nu ∈ (addSuccs lam).erase μ, F nu := by
    intro lam hlam
    exact (Finset.add_sum_erase (addSuccs lam) F (mem_addSuccs_iff_mem_remSuccs.mpr hlam)).symm
  rw [Finset.sum_congr rfl hlhs, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl hrhs, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hdouble : ∑ nu ∈ addSuccs μ, ∑ lam ∈ (remSuccs nu).erase μ, F lam =
      ∑ lam ∈ remSuccs μ, ∑ nu ∈ (addSuccs lam).erase μ, F nu := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ => ⟨μ ⊓ p.2, p.2⟩)
    · intro ⟨nu, lam⟩ hp
      simp only [Finset.mem_sigma] at hp ⊢
      have hlam_er := Finset.mem_erase.mp hp.2
      have hsup := sup_eq_of_add_rem hp.1 hlam_er.2 hlam_er.1
      have hnu' := mem_addSuccs.mp hp.1
      have hlam' := mem_remSuccs.mp hlam_er.2
      have hlat := Finset.card_inter_add_card_union μ.cells lam.cells
      rw [← YoungDiagram.cells_inf, ← YoungDiagram.cells_sup, hsup] at hlat
      exact ⟨mem_remSuccs.mpr ⟨inf_le_left, by omega⟩,
        Finset.mem_erase.mpr ⟨hlam_er.1, mem_addSuccs.mpr ⟨inf_le_right, by omega⟩⟩⟩
    · intro ⟨nu₁, lam₁⟩ hp₁ ⟨nu₂, lam₂⟩ hp₂ heq
      simp only [Finset.mem_sigma] at hp₁ hp₂
      dsimp only at heq
      have hlam_eq : lam₁ = lam₂ := by simpa using congrArg Sigma.snd heq
      have h1 := Finset.mem_erase.mp hp₁.2
      have h2 := Finset.mem_erase.mp hp₂.2
      have hnu_eq : nu₁ = nu₂ := by
        rw [← sup_eq_of_add_rem hp₁.1 h1.2 h1.1, ← sup_eq_of_add_rem hp₂.1 h2.2 h2.1, hlam_eq]
      exact Sigma.ext hnu_eq (by subst hnu_eq; exact heq_of_eq hlam_eq)
    · intro ⟨lam', nu'⟩ hp
      simp only [Finset.mem_sigma] at hp
      have hnu_er := Finset.mem_erase.mp hp.2
      have hinf := inf_eq_of_rem_add hp.1 hnu_er.2 hnu_er.1
      have hlam' := mem_remSuccs.mp hp.1
      have hnu' := mem_addSuccs.mp hnu_er.2
      have hlat := Finset.card_inter_add_card_union μ.cells nu'.cells
      rw [← YoungDiagram.cells_inf, ← YoungDiagram.cells_sup, hinf] at hlat
      have hsup1 : (μ ⊔ nu').cells.card = μ.cells.card + 1 := by omega
      have hsup2 : (μ ⊔ nu').cells.card = nu'.cells.card + 1 := by omega
      refine ⟨⟨μ ⊔ nu', nu'⟩, Finset.mem_sigma.mpr ⟨mem_addSuccs.mpr ⟨le_sup_left, hsup1⟩,
        Finset.mem_erase.mpr ⟨hnu_er.1, mem_remSuccs.mpr ⟨le_sup_right, hsup2⟩⟩⟩, ?_⟩
      dsimp only
      rw [hinf]
    · intro ⟨nu, lam⟩ _; rfl
  rw [hdouble, card_addSuccs_eq_remSuccs_add_one μ]
  ring

lemma sum_addSuccs_gFun :
    ∀ j : ℕ, ∀ μ : YoungDiagram,
      ∑ nu ∈ addSuccs μ, gFun nu j =
        gFun μ (j + 1) + gFun μ j + j * gFun μ (j - 1) := by
  intro j
  induction j with
  | zero =>
    intro μ
    have h1 : ∀ nu ∈ addSuccs μ, gFun nu 0 = 1 := fun nu _ => gFun_zero nu
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [card_addSuccs_eq_remSuccs_add_one μ, gFun_succ μ 0]
    have h2 : ∀ lam ∈ remSuccs μ, gFun lam 0 = 1 := fun lam _ => gFun_zero lam
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one, gFun_zero μ]
  | succ j ih =>
    intro μ
    have hg : ∀ nu ∈ addSuccs μ, gFun nu (j + 1) = ∑ lam ∈ remSuccs nu, gFun lam j :=
      fun nu _ => gFun_succ nu j
    rw [Finset.sum_congr rfl hg, swap_identity μ (fun lam => gFun lam j)]
    rw [Finset.sum_congr rfl (fun lam _ => ih lam)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← gFun_succ μ]
    rcases j with _ | j
    · simp only [Nat.zero_sub, zero_mul, add_zero, gFun_zero μ]
    · simp only [Nat.succ_sub_one]
      ring

def coeffA : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => coeffA k 0 + coeffA k 1
  | k + 1, j + 1 => coeffA k j + coeffA k (j + 1) + (j + 2) * coeffA k (j + 2)

lemma coeffA_gt : ∀ k j : ℕ, k < j → coeffA k j = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => rfl
  | succ k ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [coeffA, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]
      ring

lemma coeffA_self (k : ℕ) : coeffA k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [coeffA, ih, coeffA_gt k (k + 1) (by omega), coeffA_gt k (k + 2) (by omega)]
    ring

lemma ext_eq_sum_coeffA (k : ℕ) :
    ∀ μ : YoungDiagram, OMA.S_mo_444983.ext μ k = ∑ j ∈ range (k + 1), coeffA k j * gFun μ j := by
  induction k with
  | zero =>
    intro μ
    simp [ext_zero, coeffA, gFun_zero]
  | succ k ih =>
    intro μ
    rw [ext_succ μ k, Finset.sum_congr rfl (fun nu _ => ih nu), Finset.sum_comm]
    have hstep : ∀ j ∈ range (k + 1),
        (∑ nu ∈ addSuccs μ, coeffA k j * gFun nu j) =
          coeffA k j * gFun μ (j + 1) + coeffA k j * gFun μ j + coeffA k j * (j * gFun μ (j - 1)) := by
      intro j _
      rw [← Finset.mul_sum, sum_addSuccs_gFun j μ, mul_add, mul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS1 : ∑ j ∈ range (k + 1), coeffA k j * gFun μ (j + 1) =
        ∑ j ∈ range (k + 2), (if j = 0 then 0 else coeffA k (j - 1)) * gFun μ j := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    have hS2 : ∑ j ∈ range (k + 1), coeffA k j * gFun μ j =
        ∑ j ∈ range (k + 2), coeffA k j * gFun μ j := by
      symm
      rw [Finset.sum_range_succ, coeffA_gt k (k + 1) (by omega), zero_mul, add_zero]
    have hS3 : ∑ j ∈ range (k + 1), coeffA k j * (j * gFun μ (j - 1)) =
        ∑ j ∈ range (k + 2), (j + 1) * coeffA k (j + 1) * gFun μ j := by
      rw [Finset.sum_range_succ']
      simp only [zero_mul, mul_zero, add_zero]
      symm
      rw [Finset.sum_range_succ, coeffA_gt k (k + 1 + 1) (by omega), mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ, coeffA_gt k (k + 1) (by omega), mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.succ_sub_one]
      ring
    rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero =>
      simp only [coeffA, ↓reduceIte, zero_add, zero_mul, one_mul]
      ring
    | succ j =>
      simp only [coeffA, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      ring

end

end OMA.P_mo_444983_R1_H1

theorem OMA.solution : OMA.R_mo_444983_R1.H1 := by
  refine ⟨fun μ => ⟨OMA.P_mo_444983_R1_H1.gFun_self_pos μ,
    fun k hk => OMA.P_mo_444983_R1_H1.gFun_eq_zero_of_lt hk⟩, ?_⟩
  refine ⟨OMA.P_mo_444983_R1_H1.coeffA, fun μ k => ?_⟩
  have h := OMA.P_mo_444983_R1_H1.ext_eq_sum_coeffA k μ
  rw [Finset.sum_range_succ, OMA.P_mo_444983_R1_H1.coeffA_self k, one_mul, add_comm] at h
  exact h
