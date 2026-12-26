import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1
import Mathlib

-- Step Erdos568.erdos_568.R2.H2.R1.H1: transport graphRamsey bound to arbitrary finite types
-- Credit: @tanaeem-moosa

open SimpleGraph
open scoped Classical

namespace Erdos568H1

private lemma isContained_of_complete {α β : Type*} [Fintype α]
    (G : SimpleGraph α) (C : SimpleGraph β)
    (h : (completeGraph (Fin (Fintype.card α))).IsContained C) :
    G.IsContained C := by
  obtain ⟨⟨f, hf_inj⟩⟩ := h
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine ⟨⟨⟨fun x => f (e x), ?_⟩, hf_inj.comp e.injective⟩⟩
  intro x y hxy
  exact f.map_rel' (show (e x) ≠ (e y) from fun he => G.ne_of_adj hxy (e.injective he))

private lemma exists_clique_ramsey :
    ∀ a b : ℕ, ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
      (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ := by
  intro a
  induction a with
  | zero =>
    intro b
    refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, ?_⟩, ?_⟩⟩⟩
    · intro x; exact x.elim0
    · intro x; exact x.elim0
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      refine ⟨0, fun C => Or.inr ⟨⟨⟨Fin.elim0, ?_⟩, ?_⟩⟩⟩
      · intro x; exact x.elim0
      · intro x; exact x.elim0
    | succ b ihb =>
      obtain ⟨N₁, hN₁⟩ := iha (b + 1)
      obtain ⟨N₂, hN₂⟩ := ihb
      refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
      let v0 : Fin (N₁ + N₂ + 1) := ⟨0, by omega⟩
      let S₁ : Finset (Fin (N₁ + N₂ + 1)) := Finset.univ.filter fun w => C.Adj v0 w
      let S₂ : Finset (Fin (N₁ + N₂ + 1)) := Finset.univ.filter fun w => w ≠ v0 ∧ ¬ C.Adj v0 w
      have hcard : N₁ + N₂ ≤ S₁.card + S₂.card := by
        have hdisj : Disjoint S₁ S₂ := by
          refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
        have herase : Finset.univ.erase v0 ⊆ S₁ ∪ S₂ := by
          intro w hw
          have hne : w ≠ v0 := (Finset.mem_erase.mp hw).1
          by_cases hadj : C.Adj v0 w
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩)
        calc N₁ + N₂ = (Finset.univ.erase v0).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
          _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card herase
          _ = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
      by_cases h1 : N₁ ≤ S₁.card
      · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_fin, Fintype.card_coe]; exact h1 :
          Fintype.card (Fin N₁) ≤ Fintype.card S₁)
        let C₁ : SimpleGraph (Fin N₁) := C.comap (fun i => (e i).val)
        rcases hN₁ C₁ with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
        · left
          refine ⟨⟨⟨Fin.cases v0 (fun i => (e (f i)).val), ?_⟩, ?_⟩⟩
          · intro x y
            refine Fin.cases ?_ ?_ x
            · refine Fin.cases ?_ ?_ y
              · intro hxy; exact absurd rfl hxy
              · intro j _
                exact (Finset.mem_filter.mp (e (f j)).property).2
            · intro i
              refine Fin.cases ?_ ?_ y
              · intro _
                exact ((Finset.mem_filter.mp (e (f i)).property).2).symm
              · intro j hij
                have hne : i ≠ j := fun h => hij (by rw [h])
                exact f.toHom.map_rel' hne
          · intro x y
            refine Fin.cases ?_ ?_ x
            · refine Fin.cases (fun _ => rfl) ?_ y
              intro j hj
              have hadj := (Finset.mem_filter.mp (e (f j)).property).2
              exact absurd hj.symm (C.ne_of_adj hadj).symm
            · intro i
              refine Fin.cases ?_ ?_ y
              · intro hi
                have hadj := (Finset.mem_filter.mp (e (f i)).property).2
                exact absurd hi (C.ne_of_adj hadj).symm
              · intro j hij
                exact congrArg Fin.succ (f.injective' (e.injective (Subtype.ext hij)))
        · right
          refine ⟨⟨⟨fun i => (e (g i)).val, ?_⟩, ?_⟩⟩
          · intro i j hij
            have hne := (compl_adj _ _ _).mp (g.toHom.map_rel' hij)
            exact (compl_adj _ _ _).mpr ⟨fun he => hne.1 (congrArg g.toHom (g.injective' (e.injective (Subtype.ext he)))), hne.2⟩
          · intro i j hij
            exact g.injective' (e.injective (Subtype.ext hij))
      · have h2 : N₂ ≤ S₂.card := by omega
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_fin, Fintype.card_coe]; exact h2 :
          Fintype.card (Fin N₂) ≤ Fintype.card S₂)
        let C₂ : SimpleGraph (Fin N₂) := C.comap (fun i => (e i).val)
        rcases hN₂ C₂ with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
        · left
          refine ⟨⟨⟨fun i => (e (f i)).val, ?_⟩, ?_⟩⟩
          · intro i j hij
            exact f.toHom.map_rel' hij
          · intro i j hij
            exact f.injective' (e.injective (Subtype.ext hij))
        · right
          refine ⟨⟨⟨Fin.cases v0 (fun i => (e (g i)).val), ?_⟩, ?_⟩⟩
          · intro x y
            refine Fin.cases ?_ ?_ x
            · refine Fin.cases ?_ ?_ y
              · intro hxy; exact absurd rfl hxy
              · intro j _
                have hp := (Finset.mem_filter.mp (e (g j)).property).2
                exact (compl_adj _ _ _).mpr ⟨hp.1.symm, hp.2⟩
            · intro i
              refine Fin.cases ?_ ?_ y
              · intro _
                have hp := (Finset.mem_filter.mp (e (g i)).property).2
                exact (compl_adj _ _ _).mpr ⟨hp.1, fun h => hp.2 h.symm⟩
              · intro j hij
                have hne : i ≠ j := fun h => hij (by rw [h])
                have hgc := (compl_adj _ _ _).mp (g.toHom.map_rel' hne)
                exact (compl_adj _ _ _).mpr
                  ⟨fun he => hgc.1 (congrArg g.toHom (g.injective' (e.injective (Subtype.ext he)))), hgc.2⟩
          · intro x y
            refine Fin.cases ?_ ?_ x
            · refine Fin.cases (fun _ => rfl) ?_ y
              intro j hj
              have hp := (Finset.mem_filter.mp (e (g j)).property).2
              exact absurd hj.symm hp.1
            · intro i
              refine Fin.cases ?_ ?_ y
              · intro hi
                have hp := (Finset.mem_filter.mp (e (g i)).property).2
                exact absurd hi hp.1
              · intro j hij
                exact congrArg Fin.succ (g.injective' (e.injective (Subtype.ext hij)))

private lemma graphRamsey_spec {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    ∀ C : SimpleGraph (Fin (graphRamsey G H)), G.IsContained C ∨ H.IsContained Cᶜ := by
  have hne : {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}.Nonempty := by
    obtain ⟨N, hN⟩ := exists_clique_ramsey (Fintype.card α) (Fintype.card β)
    refine ⟨N, fun C => ?_⟩
    rcases hN C with h1 | h2
    · exact Or.inl (isContained_of_complete G C h1)
    · exact Or.inr (isContained_of_complete H Cᶜ h2)
  exact Nat.sInf_mem hne

end Erdos568H1

open Erdos568H1 in
theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2_H2_R1.H1 := by
  intro V U W _ _ _ G H R hle
  let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let ι : Fin (graphRamsey G (completeGraph (Fin (Fintype.card U)))) → W :=
    fun i => eW (Fin.castLE hle i)
  have hι_inj : Function.Injective ι := eW.injective.comp (Fin.castLE_injective hle)
  rcases graphRamsey_spec G (completeGraph (Fin (Fintype.card U))) (R.comap ι) with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · left
    refine ⟨⟨⟨fun x => ι (f x), ?_⟩, hι_inj.comp f.injective'⟩⟩
    intro x y hxy
    exact f.toHom.map_rel' hxy
  · right
    let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
    refine ⟨⟨⟨fun x => ι (g (eU x)), ?_⟩, (hι_inj.comp g.injective').comp eU.injective⟩⟩
    intro x y hxy
    have hne : eU x ≠ eU y := fun he => H.ne_of_adj hxy (eU.injective he)
    have hgc := (compl_adj _ _ _).mp (g.toHom.map_rel' hne)
    exact (compl_adj _ _ _).mpr ⟨fun he => hgc.1 (hι_inj he), hgc.2⟩
