import OMAReductions.R_mo_444983_R1

namespace OMA.P_mo_444983_R1_H2

open Finset

noncomputable section

def downChain (μ : YoungDiagram) (k : ℕ) : Set (Fin (k + 1) → YoungDiagram) :=
  {c | c 0 = μ ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card + 1}

def gFun (μ : YoungDiagram) (k : ℕ) : ℕ := (downChain μ k).ncard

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

def diffFinset {k : ℕ} (c : Fin (k + 1) → YoungDiagram) (i : Fin k) : Finset (ℕ × ℕ) :=
  (c i.castSucc).cells \ (c i.succ).cells

def pickCell {k : ℕ} (c : Fin (k + 1) → YoungDiagram) (i : Fin k) : ℕ × ℕ :=
  if h : (diffFinset c i).Nonempty then h.choose else (0, 0)

lemma diffFinset_eq_singleton {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ downChain μ k) (i : Fin k) :
    diffFinset c i = {pickCell c i} := by
  have hsub : (c i.succ).cells ⊆ (c i.castSucc).cells :=
    YoungDiagram.cells_subset_iff.mpr (hc.2 i).1
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  have hcard1 : (diffFinset c i).card = 1 := by
    change ((c i.castSucc).cells \ (c i.succ).cells).card = 1
    have hEq := (hc.2 i).2
    omega
  have hne : (diffFinset c i).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : pickCell c i ∈ diffFinset c i := by
    simp only [pickCell, hne, ↓reduceDIte]
    exact hne.choose_spec
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
  rw [hx] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

lemma pickCell_mem_mu {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ downChain μ k) (i : Fin k) : pickCell c i ∈ μ.cells := by
  have hm : pickCell c i ∈ diffFinset c i := by
    rw [diffFinset_eq_singleton hc i]; exact Finset.mem_singleton_self _
  have hm1 : pickCell c i ∈ (c i.castSucc).cells := (Finset.mem_sdiff.mp hm).1
  have hle : c i.castSucc ≤ μ := hc.1 ▸ downChain_anti hc 0 i.castSucc (Fin.zero_le _)
  exact YoungDiagram.cells_subset_iff.mpr hle hm1

lemma pickCell_inj {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ downChain μ k) : Function.Injective (pickCell c) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm_i : pickCell c i ∈ diffFinset c i := by
      rw [diffFinset_eq_singleton hc i]; exact Finset.mem_singleton_self _
    have hnot : pickCell c i ∉ (c i.succ).cells := (Finset.mem_sdiff.mp hm_i).2
    have hm_j : pickCell c j ∈ diffFinset c j := by
      rw [diffFinset_eq_singleton hc j]; exact Finset.mem_singleton_self _
    have hm_j1 : pickCell c j ∈ (c j.castSucc).cells := (Finset.mem_sdiff.mp hm_j).1
    have hle : c j.castSucc ≤ c i.succ := downChain_anti hc i.succ j.castSucc (by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hlt)
    have hmem : pickCell c j ∈ (c i.succ).cells :=
      YoungDiagram.cells_subset_iff.mpr hle hm_j1
    exact hnot (hij ▸ hmem)
  · have hm_j : pickCell c j ∈ diffFinset c j := by
      rw [diffFinset_eq_singleton hc j]; exact Finset.mem_singleton_self _
    have hnot : pickCell c j ∉ (c j.succ).cells := (Finset.mem_sdiff.mp hm_j).2
    have hm_i : pickCell c i ∈ diffFinset c i := by
      rw [diffFinset_eq_singleton hc i]; exact Finset.mem_singleton_self _
    have hm_i1 : pickCell c i ∈ (c i.castSucc).cells := (Finset.mem_sdiff.mp hm_i).1
    have hle : c i.castSucc ≤ c j.succ := downChain_anti hc j.succ i.castSucc (by
      change j.val + 1 ≤ i.val
      exact Nat.succ_le_of_lt hlt)
    have hmem : pickCell c i ∈ (c j.succ).cells :=
      YoungDiagram.cells_subset_iff.mpr hle hm_i1
    exact hnot (hij.symm ▸ hmem)

lemma cells_eq_sdiff_image {μ : YoungDiagram} {k : ℕ} {c : Fin (k + 1) → YoungDiagram}
    (hc : c ∈ downChain μ k) :
    ∀ m : ℕ, (hm : m ≤ k) → (c ⟨m, by omega⟩).cells =
      μ.cells \ ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < m)).image (pickCell c) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
    rw [h0, hc.1]
    ext x; simp
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have stepSub : (c ⟨m + 1, by omega⟩).cells ⊆ (c ⟨m, by omega⟩).cells :=
      YoungDiagram.cells_subset_iff.mpr (hc.2 ⟨m, by omega⟩).1
    have hEqDiff : (c ⟨m + 1, by omega⟩).cells =
        (c ⟨m, by omega⟩).cells \ diffFinset c ⟨m, by omega⟩ := by
      ext x
      simp only [diffFinset, Finset.mem_sdiff]
      constructor
      · intro hx
        exact ⟨stepSub hx, fun h => h.2 hx⟩
      · rintro ⟨hx, hnot⟩
        by_contra hxm
        exact hnot ⟨hx, hxm⟩
    rw [hEqDiff, ihm, diffFinset_eq_singleton hc ⟨m, by omega⟩]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hxμ, hnot1⟩, hxne⟩
      refine ⟨hxμ, ?_⟩
      rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact hnot1 ⟨i, hlt, rfl⟩
      · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq
        exact hxne (congrArg (pickCell c) hieq)
    · rintro ⟨hxμ, hnot2⟩
      refine ⟨⟨hxμ, ?_⟩, ?_⟩
      · rintro ⟨i, hi, rfl⟩
        exact hnot2 ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · intro hxm
        exact hnot2 ⟨⟨m, by omega⟩, Nat.lt_succ_self m, hxm.symm⟩

lemma descFactorial_le_factorial {n : ℕ} : ∀ {k : ℕ}, k ≤ n → n.descFactorial k ≤ n.factorial := by
  intro k hk
  have hmono : ∀ m : ℕ, k + m ≤ n → n.descFactorial k ≤ n.descFactorial (k + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      rw [← Nat.add_assoc, Nat.descFactorial_succ]
      have hpos : 1 ≤ n - (k + m) := by omega
      calc n.descFactorial k ≤ n.descFactorial (k + m) := h1
        _ = 1 * n.descFactorial (k + m) := (one_mul _).symm
        _ ≤ (n - (k + m)) * n.descFactorial (k + m) := Nat.mul_le_mul_right _ hpos
  have hn : k + (n - k) = n := Nat.add_sub_cancel' hk
  calc n.descFactorial k ≤ n.descFactorial (k + (n - k)) := hmono (n - k) (by omega)
    _ = n.descFactorial n := by rw [hn]
    _ = n.factorial := Nat.descFactorial_self n

lemma gFun_lt_factorial_add_two {μ : YoungDiagram} {k : ℕ} (hk : k ≤ μ.cells.card) :
    gFun μ k < μ.cells.card.factorial + 2 := by
  classical
  let toEmbed (c : Fin (k + 1) → YoungDiagram) (hc : c ∈ downChain μ k) : Fin k ↪ μ.cells :=
    ⟨fun i => ⟨pickCell c i, pickCell_mem_mu hc i⟩, fun i j hij =>
      pickCell_inj hc (congrArg Subtype.val hij)⟩
  let f : (Fin (k + 1) → YoungDiagram) → Option (Fin k ↪ μ.cells) :=
    fun c => if hc : c ∈ downChain μ k then some (toEmbed c hc) else none
  have hf_mem : ∀ c ∈ downChain μ k, f c ∈ (Set.univ : Set (Option (Fin k ↪ μ.cells))) :=
    fun _ _ => Set.mem_univ _
  have hf_inj : Set.InjOn f (downChain μ k) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hsome : some (toEmbed c₁ hc₁) = some (toEmbed c₂ hc₂) := by
      simpa only [f, hc₁, hc₂, ↓reduceDIte] using heq
    have hemb : toEmbed c₁ hc₁ = toEmbed c₂ hc₂ := Option.some.inj hsome
    have hpick : pickCell c₁ = pickCell c₂ := by
      funext i
      exact congrArg (fun e : Fin k ↪ μ.cells => (e i).1) hemb
    funext j
    have hj : j.val ≤ k := by omega
    have hcells : (c₁ j).cells = (c₂ j).cells := by
      have h1 := cells_eq_sdiff_image hc₁ j.val hj
      have h2 := cells_eq_sdiff_image hc₂ j.val hj
      have hfin : (⟨j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
      rw [hfin] at h1 h2
      rw [h1, h2, hpick]
    ext p
    rw [hcells]
  have hle_ncard : gFun μ k ≤ (Set.univ : Set (Option (Fin k ↪ μ.cells))).ncard :=
    Set.ncard_le_ncard_of_injOn f hf_mem hf_inj Set.finite_univ
  have hcard_opt : (Set.univ : Set (Option (Fin k ↪ μ.cells))).ncard =
      Fintype.card (Fin k ↪ μ.cells) + 1 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option]
  have hcard_emb : Fintype.card (Fin k ↪ μ.cells) = μ.cells.card.descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  have hdesc := descFactorial_le_factorial hk
  omega

def rect (r c : ℕ) : YoungDiagram where
  cells := Finset.range r ×ˢ Finset.range c
  isLowerSet := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨lt_of_le_of_lt hle.1 hmem.1, lt_of_le_of_lt hle.2 hmem.2⟩

lemma mem_rect {r c i j : ℕ} : (i, j) ∈ rect r c ↔ i < r ∧ j < c := by
  change (i, j) ∈ (rect r c).cells ↔ i < r ∧ j < c
  simp [rect]

lemma card_rect (r c : ℕ) : (rect r c).cells.card = r * c := by
  simp [rect]

lemma rect_transpose (r c : ℕ) : (rect r c).transpose = rect c r := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_rect]
  exact and_comm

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

lemma eraseOuter_downChain {μ : YoungDiagram} {i j : ℕ} (hij : (i, j) ∈ μ)
    (hi : (i + 1, j) ∉ μ) (hj : (i, j + 1) ∉ μ) :
    (fun t : Fin 2 => if t = 0 then μ else eraseOuter μ i j hi hj) ∈ downChain μ 1 := by
  refine ⟨rfl, ?_⟩
  intro idx
  fin_cases idx
  constructor
  · intro x hx
    exact Finset.erase_subset _ _ hx
  · change μ.cells.card = (μ.cells.erase (i, j)).card + 1
    exact (Finset.card_erase_add_one hij).symm

lemma rect_of_gFun_one_le_one {μ : YoungDiagram} (hpos : 0 < μ.cells.card)
    (hle : gFun μ 1 ≤ 1) :
    1 ≤ μ.colLen 0 ∧ 1 ≤ μ.rowLen 0 ∧ μ = rect (μ.colLen 0) (μ.rowLen 0) := by
  let r := μ.colLen 0
  let c := μ.rowLen 0
  have h00 : (0, 0) ∈ μ := by
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hpos
    exact μ.up_left_mem (Nat.zero_le x) (Nat.zero_le y) hxy
  have hr : 1 ≤ r := YoungDiagram.mem_iff_lt_colLen.mp h00
  have hc : 1 ≤ c := YoungDiagram.mem_iff_lt_rowLen.mp h00
  have corner : (r - 1, c - 1) ∈ μ := by
    by_contra hnot
    let c' := μ.rowLen (r - 1)
    have hmem1 : (r - 1, 0) ∈ μ :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r - 1 < r)
    have hc' : 1 ≤ c' := YoungDiagram.mem_iff_lt_rowLen.mp hmem1
    have h1 : (r - 1, c' - 1) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : c' - 1 < c')
    have hr_not : (r, 0) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_colLen]; omega
    have hi1 : (r - 1 + 1, c' - 1) ∉ μ := by
      intro hmem
      have h0 := μ.up_left_mem le_rfl (Nat.zero_le _) hmem
      rw [Nat.sub_add_cancel hr] at h0
      exact hr_not h0
    have hj1 : (r - 1, c' - 1 + 1) ∉ μ := by
      rw [Nat.sub_add_cancel hc', YoungDiagram.mem_iff_lt_rowLen]; omega
    let r' := μ.colLen (c - 1)
    have hmem2 : (0, c - 1) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : c - 1 < c)
    have hr' : 1 ≤ r' := YoungDiagram.mem_iff_lt_colLen.mp hmem2
    have hr'_lt : r' < r := by
      by_contra hge
      have hsub : r - 1 < r' := by omega
      exact hnot (YoungDiagram.mem_iff_lt_colLen.mpr hsub)
    have h2 : (r' - 1, c - 1) ∈ μ :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega : r' - 1 < r')
    have hc_not : (0, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hi2 : (r' - 1 + 1, c - 1) ∉ μ := by
      rw [Nat.sub_add_cancel hr', YoungDiagram.mem_iff_lt_colLen]; omega
    have hj2 : (r' - 1, c - 1 + 1) ∉ μ := by
      intro hmem
      have h0 := μ.up_left_mem (Nat.zero_le _) le_rfl hmem
      rw [Nat.sub_add_cancel hc] at h0
      exact hc_not h0
    let f₁ : Fin 2 → YoungDiagram := fun t => if t = 0 then μ else eraseOuter μ (r - 1) (c' - 1) hi1 hj1
    let f₂ : Fin 2 → YoungDiagram := fun t => if t = 0 then μ else eraseOuter μ (r' - 1) (c - 1) hi2 hj2
    have hf₁ : f₁ ∈ downChain μ 1 := eraseOuter_downChain h1 hi1 hj1
    have hf₂ : f₂ ∈ downChain μ 1 := eraseOuter_downChain h2 hi2 hj2
    have hne : f₁ ≠ f₂ := by
      intro heq
      have h1eq := congrFun heq 1
      have hm1 : (r' - 1, c - 1) ∈ (f₁ 1).cells := by
        simp only [f₁, Fin.reduceEq, ↓reduceIte, eraseOuter, Finset.mem_erase, YoungDiagram.mem_cells]
        refine ⟨?_, h2⟩
        intro heq2
        have := congrArg Prod.fst heq2
        omega
      rw [h1eq] at hm1
      simp only [f₂, Fin.reduceEq, ↓reduceIte, eraseOuter, Finset.mem_erase] at hm1
      exact hm1.1 rfl
    have hsub : ({f₁, f₂} : Set (Fin 2 → YoungDiagram)) ⊆ downChain μ 1 := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ gFun μ 1 := by
      have hpair : ({f₁, f₂} : Set (Fin 2 → YoungDiagram)).ncard = 2 := by
        rw [Set.ncard_pair hne]
      calc 2 = ({f₁, f₂} : Set (Fin 2 → YoungDiagram)).ncard := hpair.symm
        _ ≤ (downChain μ 1).ncard := Set.ncard_le_ncard hsub (downChain_finite μ 1)
    omega
  refine ⟨hr, hc, ?_⟩
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_rect]
  constructor
  · intro hij
    have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
    have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have hci := μ.colLen_anti 0 j (Nat.zero_le _)
    have hri := μ.rowLen_anti 0 i (Nat.zero_le _)
    exact ⟨lt_of_lt_of_le hi hci, lt_of_lt_of_le hj hri⟩
  · rintro ⟨hi, hj⟩
    exact μ.up_left_mem (by omega) (by omega) corner

def upChain (r c k : ℕ) : Set (Fin (k + 1) → YoungDiagram) :=
  {d | d 0 = ⊥ ∧ ∀ i : Fin k,
    d i.castSucc ≤ d i.succ ∧ (d i.succ).cells.card = (d i.castSucc).cells.card + 1 ∧
      d i.succ ≤ rect r c}

lemma upChain_le_rect {r c k : ℕ} {d : Fin (k + 1) → YoungDiagram} (hd : d ∈ upChain r c k) :
    ∀ j : Fin (k + 1), d j ≤ rect r c := by
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [hd.1]
    intro p hp
    exact (YoungDiagram.notMem_bot p hp).elim
  | succ i =>
    exact (hd.2 i).2.2

lemma upChain_finite (r c k : ℕ) : (upChain r c k).Finite := by
  classical
  let toSub : (Fin (k + 1) → YoungDiagram) → (Fin (k + 1) → (rect r c).cells.powerset) :=
    fun d j => if h : (d j).cells ⊆ (rect r c).cells then ⟨(d j).cells, Finset.mem_powerset.mpr h⟩
      else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hmap : Set.MapsTo toSub (upChain r c k) Set.univ := fun _ _ => Set.mem_univ _
  have hinj : Set.InjOn toSub (upChain r c k) := by
    intro d₁ hd₁ d₂ hd₂ heq
    funext j
    have h1 : (d₁ j).cells ⊆ (rect r c).cells :=
      YoungDiagram.cells_subset_iff.mpr (upChain_le_rect hd₁ j)
    have h2 : (d₂ j).cells ⊆ (rect r c).cells :=
      YoungDiagram.cells_subset_iff.mpr (upChain_le_rect hd₂ j)
    have hj := congrFun heq j
    simp only [toSub, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at hj
    ext p
    rw [hj]
  exact Set.Finite.of_injOn hmap hinj Set.finite_univ

def rotComp (r c : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range r ×ˢ Finset.range c).filter fun p => (r - 1 - p.1, c - 1 - p.2) ∉ μ.cells
  isLowerSet := by
    intro a b hle hmem
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    have hi : b.1 ≤ a.1 := hle.1
    have hj : b.2 ≤ a.2 := hle.2
    refine ⟨⟨lt_of_le_of_lt hi hmem.1.1, lt_of_le_of_lt hj hmem.1.2⟩, ?_⟩
    intro hmem'
    exact hmem.2 (μ.up_left_mem (by omega) (by omega) hmem')

lemma mem_rotComp {r c : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ rotComp r c μ ↔ i < r ∧ j < c ∧ (r - 1 - i, c - 1 - j) ∉ μ := by
  simp [rotComp, YoungDiagram.mem_cells, and_assoc]

lemma rotComp_le_rect (r c : ℕ) (μ : YoungDiagram) : rotComp r c μ ≤ rect r c := by
  intro ⟨i, j⟩ hmem
  rw [mem_rotComp] at hmem
  rw [mem_rect]
  exact ⟨hmem.1, hmem.2.1⟩

lemma rotComp_rect (r c : ℕ) : rotComp r c (rect r c) = ⊥ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_rotComp, YoungDiagram.notMem_bot, iff_false, not_and]
  intro hi hj hnot
  apply hnot
  rw [mem_rect]
  exact ⟨by omega, by omega⟩

lemma rotComp_bot (r c : ℕ) : rotComp r c ⊥ = rect r c := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_rotComp, mem_rect, YoungDiagram.notMem_bot, not_false_eq_true, and_true]

lemma rotComp_invol {r c : ℕ} {μ : YoungDiagram} (hle : μ ≤ rect r c) :
    rotComp r c (rotComp r c μ) = μ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_rotComp]
  constructor
  · rintro ⟨hi, hj, hnot⟩
    by_contra hm
    apply hnot
    refine ⟨by omega, by omega, ?_⟩
    rw [show r - 1 - (r - 1 - i) = i by omega, show c - 1 - (c - 1 - j) = j by omega]
    exact hm
  · intro hm
    have hr := mem_rect.mp (hle hm)
    refine ⟨hr.1, hr.2, ?_⟩
    intro ⟨_, _, hnot⟩
    apply hnot
    rw [show r - 1 - (r - 1 - i) = i by omega, show c - 1 - (c - 1 - j) = j by omega]
    exact hm

lemma rotComp_anti {r c : ℕ} {μ ν : YoungDiagram} (hle : μ ≤ ν) :
    rotComp r c ν ≤ rotComp r c μ := by
  intro ⟨i, j⟩ hmem
  rw [mem_rotComp] at hmem ⊢
  exact ⟨hmem.1, hmem.2.1, fun hm => hmem.2.2 (hle hm)⟩

lemma rotComp_card {r c : ℕ} {μ : YoungDiagram} (hle : μ ≤ rect r c) :
    (rotComp r c μ).cells.card + μ.cells.card = r * c := by
  have hsub : (rotComp r c μ).cells.card = ((rect r c).cells \ μ.cells).card := by
    apply Finset.card_bij (fun p _ => (r - 1 - p.1, c - 1 - p.2))
    · intro ⟨i, j⟩ hp
      rw [YoungDiagram.mem_cells, mem_rotComp] at hp
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_rect]
      exact ⟨⟨by omega, by omega⟩, hp.2.2⟩
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      rw [YoungDiagram.mem_cells, mem_rotComp] at h₁ h₂
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp at hfst hsnd
      exact Prod.ext (by omega) (by omega)
    · intro ⟨i, j⟩ hp
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_rect] at hp
      refine ⟨(r - 1 - i, c - 1 - j), ?_, ?_⟩
      · rw [YoungDiagram.mem_cells, mem_rotComp]
        refine ⟨by omega, by omega, ?_⟩
        rw [show r - 1 - (r - 1 - i) = i by omega, show c - 1 - (c - 1 - j) = j by omega]
        exact hp.2
      · exact Prod.ext (by omega) (by omega)
  have hsub_mu : μ.cells ⊆ (rect r c).cells := YoungDiagram.cells_subset_iff.mpr hle
  have hadd := Finset.card_sdiff_add_card_eq_card hsub_mu
  rw [hsub, hadd, card_rect]

lemma gFun_rect_eq_upChain (r c k : ℕ) :
    gFun (rect r c) k = (upChain r c k).ncard := by
  classical
  let toUp : (Fin (k + 1) → YoungDiagram) → (Fin (k + 1) → YoungDiagram) :=
    fun f j => rotComp r c (f j)
  have hfwd : ∀ f ∈ downChain (rect r c) k, toUp f ∈ upChain r c k := by
    intro f hf
    refine ⟨?_, ?_⟩
    · simp only [toUp, hf.1, rotComp_rect]
    · intro i
      have hfi := hf.2 i
      have hle1 : f i.succ ≤ rect r c := hf.1 ▸ downChain_anti hf 0 i.succ (Fin.zero_le _)
      have hle2 : f i.castSucc ≤ rect r c := hf.1 ▸ downChain_anti hf 0 i.castSucc (Fin.zero_le _)
      have hc1 := rotComp_card hle1
      have hc2 := rotComp_card hle2
      refine ⟨rotComp_anti hfi.1, ?_, rotComp_le_rect r c (f i.succ)⟩
      dsimp only [toUp]
      omega
  have hbwd : ∀ d ∈ upChain r c k, toUp d ∈ downChain (rect r c) k := by
    intro d hd
    refine ⟨?_, ?_⟩
    · simp only [toUp, hd.1, rotComp_bot]
    · intro i
      have hdi := hd.2 i
      have hle1 : d i.castSucc ≤ rect r c := upChain_le_rect hd i.castSucc
      have hle2 : d i.succ ≤ rect r c := hdi.2.2
      have hc1 := rotComp_card hle1
      have hc2 := rotComp_card hle2
      refine ⟨rotComp_anti hdi.1, ?_⟩
      dsimp only [toUp]
      omega
  have hequiv : downChain (rect r c) k ≃ upChain r c k :=
    { toFun := fun f => ⟨toUp f.1, hfwd f.1 f.2⟩
      invFun := fun d => ⟨toUp d.1, hbwd d.1 d.2⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext j
        have hle : f.1 j ≤ rect r c := by
          have h0 := downChain_anti f.2 0 j (Fin.zero_le _)
          rwa [f.2.1] at h0
        exact rotComp_invol hle
      right_inv := fun d => by
        apply Subtype.ext
        funext j
        exact rotComp_invol (upChain_le_rect d.2 j) }
  exact Set.ncard_congr' hequiv

lemma upChain_card {r c k : ℕ} {d : Fin (k + 1) → YoungDiagram} (hd : d ∈ upChain r c k) :
    ∀ j : Fin (k + 1), (d j).cells.card = j.val := by
  intro j
  have hrec : ∀ m : ℕ, (hm : m < k + 1) → (d ⟨m, hm⟩).cells.card = m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, hd.1, YoungDiagram.cells_bot, Finset.card_empty]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let i : Fin k := ⟨m, by omega⟩
      have hstep := (hd.2 i).2.1
      have h1 : i.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      have h2 : i.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hstep
      omega
  have := hrec j.val j.isLt
  simpa using this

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

lemma upChain_subset_of_le {r₁ c₁ r₂ c₂ k : ℕ} (hr : k ≤ r₂) (hc : k ≤ c₂) :
    upChain r₁ c₁ k ⊆ upChain r₂ c₂ k := by
  intro d hd
  refine ⟨hd.1, fun i => ⟨(hd.2 i).1, (hd.2 i).2.1, ?_⟩⟩
  intro ⟨x, y⟩ hxy
  have hlt := cell_lt_card hxy
  have hcard := upChain_card hd i.succ
  have hval : i.succ.val ≤ k := by change i.val + 1 ≤ k; omega
  rw [mem_rect]
  omega

lemma colChain_mem {r c k : ℕ} (hr : k ≤ r) (hc : 1 ≤ c) :
    (fun j : Fin (k + 1) => rect j.val 1) ∈ upChain r c k := by
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩; simp [rect]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, y⟩ hxy
      dsimp only at hxy ⊢
      rw [mem_rect] at hxy ⊢
      simp only [Fin.val_castSucc, Fin.val_succ] at hxy ⊢
      exact ⟨by omega, hxy.2⟩
    · simp only [card_rect, mul_one, Fin.val_succ, Fin.val_castSucc]
    · intro ⟨x, y⟩ hxy
      dsimp only at hxy
      rw [mem_rect] at hxy ⊢
      have hi : i.succ.val ≤ k := by change i.val + 1 ≤ k; omega
      exact ⟨by omega, by omega⟩

lemma rowChain_mem {r c k : ℕ} (hr : 1 ≤ r) (hc : k ≤ c) :
    (fun j : Fin (k + 1) => rect 1 j.val) ∈ upChain r c k := by
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩; simp [rect]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, y⟩ hxy
      dsimp only at hxy ⊢
      rw [mem_rect] at hxy ⊢
      simp only [Fin.val_castSucc, Fin.val_succ] at hxy ⊢
      exact ⟨hxy.1, by omega⟩
    · simp only [card_rect, one_mul, Fin.val_succ, Fin.val_castSucc]
    · intro ⟨x, y⟩ hxy
      dsimp only at hxy
      rw [mem_rect] at hxy ⊢
      have hi : i.succ.val ≤ k := by change i.val + 1 ≤ k; omega
      exact ⟨by omega, by omega⟩

lemma gFun_rect_strict_lt {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : 1 ≤ r₁) (hc₁ : 1 ≤ c₁)
    (hlt : min r₁ c₁ < min r₂ c₂) :
    gFun (rect r₁ c₁) (min r₁ c₁ + 1) < gFun (rect r₂ c₂) (min r₁ c₁ + 1) := by
  let k := min r₁ c₁ + 1
  have hk_def : k = min r₁ c₁ + 1 := rfl
  have hk_r₂ : k ≤ r₂ := by omega
  have hk_c₂ : k ≤ c₂ := by omega
  have hsub : upChain r₁ c₁ k ⊆ upChain r₂ c₂ k := upChain_subset_of_le hk_r₂ hk_c₂
  have hssub : upChain r₁ c₁ k ⊂ upChain r₂ c₂ k := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    rcases min_choice r₁ c₁ with hr_min | hc_min
    · let ch : Fin (k + 1) → YoungDiagram := fun j => rect j.val 1
      have hmem2 : ch ∈ upChain r₂ c₂ k := colChain_mem hk_r₂ (by omega)
      rw [← heq] at hmem2
      have hlast := upChain_le_rect hmem2 ⟨k, Nat.lt_succ_self k⟩
      have hcell : (r₁, 0) ∈ ch ⟨k, Nat.lt_succ_self k⟩ := by
        dsimp only [ch]; rw [mem_rect]; exact ⟨by omega, by omega⟩
      have hnot : (r₁, 0) ∉ rect r₁ c₁ := by
        rw [mem_rect]; omega
      exact hnot (hlast hcell)
    · let ch : Fin (k + 1) → YoungDiagram := fun j => rect 1 j.val
      have hmem2 : ch ∈ upChain r₂ c₂ k := rowChain_mem (by omega) hk_c₂
      rw [← heq] at hmem2
      have hlast := upChain_le_rect hmem2 ⟨k, Nat.lt_succ_self k⟩
      have hcell : (0, c₁) ∈ ch ⟨k, Nat.lt_succ_self k⟩ := by
        dsimp only [ch]; rw [mem_rect]; exact ⟨by omega, by omega⟩
      have hnot : (0, c₁) ∉ rect r₁ c₁ := by
        rw [mem_rect]; omega
      exact hnot (hlast hcell)
  rw [gFun_rect_eq_upChain, gFun_rect_eq_upChain]
  exact Set.ncard_lt_ncard hssub (upChain_finite r₂ c₂ k)

end

end OMA.P_mo_444983_R1_H2

theorem OMA.solution : OMA.R_mo_444983_R1.H2 := by
  intro n μ ν hμn hνn hμ1 hν1 hcode
  change OMA.P_mo_444983_R1_H2.gFun μ 1 ≤ 1 at hμ1
  change OMA.P_mo_444983_R1_H2.gFun ν 1 ≤ 1 at hν1
  have hg_lt : ∀ (ρ : YoungDiagram) (hρ : ρ.cells.card = n) (k : ℕ), k ∈ List.range (n + 1) →
      OMA.P_mo_444983_R1_H2.gFun ρ k < n.factorial + 2 := by
    intro ρ hρ k hk
    have hk_le : k ≤ ρ.cells.card := by
      have := List.mem_range.mp hk
      omega
    rw [← hρ]
    exact OMA.P_mo_444983_R1_H2.gFun_lt_factorial_add_two hk_le
  let L₁ := (List.range (n + 1)).map (OMA.P_mo_444983_R1_H2.gFun μ)
  let L₂ := (List.range (n + 1)).map (OMA.P_mo_444983_R1_H2.gFun ν)
  have hlen : L₁.length = L₂.length := by simp [L₁, L₂]
  have hw₁ : ∀ l ∈ L₁, l < n.factorial + 2 := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact hg_lt μ hμn k hk
  have hw₂ : ∀ l ∈ L₂, l < n.factorial + 2 := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact hg_lt ν hνn k hk
  have hbase : 1 < n.factorial + 2 := by
    have := Nat.factorial_pos n
    omega
  have hlist : L₁ = L₂ := Nat.ofDigits_inj_of_len_eq hbase hlen hw₁ hw₂ hcode
  have hg_eq : ∀ k : ℕ, k ≤ n →
      OMA.P_mo_444983_R1_H2.gFun μ k = OMA.P_mo_444983_R1_H2.gFun ν k := by
    intro k hk
    have hkmem : k < (List.range (n + 1)).length := by simp; omega
    have hget := congrArg (fun L : List ℕ => L[k]?) hlist
    simp only [L₁, L₂, List.getElem?_map, List.getElem?_range (by omega : k < n + 1)] at hget
    exact Option.some.inj hget
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hμbot : μ = ⊥ := by
      ext p
      constructor
      · intro hp
        have := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      · intro hp
        exact (YoungDiagram.notMem_bot p hp).elim
    have hνbot : ν = ⊥ := by
      ext p
      constructor
      · intro hp
        have := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      · intro hp
        exact (YoungDiagram.notMem_bot p hp).elim
    left
    exact hνbot.trans hμbot.symm
  · obtain ⟨hr₁, hc₁, hμrect⟩ := OMA.P_mo_444983_R1_H2.rect_of_gFun_one_le_one (by omega) hμ1
    obtain ⟨hr₂, hc₂, hνrect⟩ := OMA.P_mo_444983_R1_H2.rect_of_gFun_one_le_one (by omega) hν1
    set r₁ := μ.colLen 0
    set c₁ := μ.rowLen 0
    set r₂ := ν.colLen 0
    set c₂ := ν.rowLen 0
    have harea₁ : r₁ * c₁ = n := by
      rw [← OMA.P_mo_444983_R1_H2.card_rect r₁ c₁, ← hμrect, hμn]
    have harea₂ : r₂ * c₂ = n := by
      rw [← OMA.P_mo_444983_R1_H2.card_rect r₂ c₂, ← hνrect, hνn]
    have hmin_eq : min r₁ c₁ = min r₂ c₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hk_le : min r₁ c₁ + 1 ≤ n := by
          have h1 : min r₁ c₁ + 1 ≤ min r₂ c₂ := hlt
          have h2 : min r₂ c₂ ≤ r₂ := min_le_left _ _
          have h3 : r₂ ≤ r₂ * c₂ := Nat.le_mul_of_pos_right r₂ (by omega)
          omega
        have hltg := OMA.P_mo_444983_R1_H2.gFun_rect_strict_lt hr₁ hc₁ hlt
        have heqg := hg_eq (min r₁ c₁ + 1) hk_le
        rw [hμrect, hνrect] at heqg
        omega
      · have hk_le : min r₂ c₂ + 1 ≤ n := by
          have h1 : min r₂ c₂ + 1 ≤ min r₁ c₁ := hlt
          have h2 : min r₁ c₁ ≤ r₁ := min_le_left _ _
          have h3 : r₁ ≤ r₁ * c₁ := Nat.le_mul_of_pos_right r₁ (by omega)
          omega
        have hltg := OMA.P_mo_444983_R1_H2.gFun_rect_strict_lt hr₂ hc₂ hlt
        have heqg := hg_eq (min r₂ c₂ + 1) hk_le
        rw [hμrect, hνrect] at heqg
        omega
    have hmax_eq : max r₁ c₁ = max r₂ c₂ := by
      have hm1 : min r₁ c₁ * max r₁ c₁ = r₁ * c₁ := min_mul_max r₁ c₁
      have hm2 : min r₂ c₂ * max r₂ c₂ = r₂ * c₂ := min_mul_max r₂ c₂
      have hmpos : 0 < min r₁ c₁ := lt_min hr₁ hc₁
      have hprod : min r₁ c₁ * max r₁ c₁ = min r₁ c₁ * max r₂ c₂ := by
        calc min r₁ c₁ * max r₁ c₁ = r₁ * c₁ := hm1
          _ = n := harea₁
          _ = r₂ * c₂ := harea₂.symm
          _ = min r₂ c₂ * max r₂ c₂ := hm2.symm
          _ = min r₁ c₁ * max r₂ c₂ := by rw [hmin_eq]
      exact Nat.mul_left_cancel hmpos hprod
    have hcases : (r₂ = r₁ ∧ c₂ = c₁) ∨ (r₂ = c₁ ∧ c₂ = r₁) := by
      have ha1 := min_choice r₁ c₁
      have ha2 := min_choice r₂ c₂
      omega
    rcases hcases with ⟨hr_eq, hc_eq⟩ | ⟨hr_eq, hc_eq⟩
    · left; rw [hνrect, hμrect, hr_eq, hc_eq]
    · right; rw [hνrect, hμrect, hr_eq, hc_eq, OMA.P_mo_444983_R1_H2.rect_transpose]
