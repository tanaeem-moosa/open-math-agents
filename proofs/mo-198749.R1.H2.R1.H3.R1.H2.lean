import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1
import Mathlib

-- Step mo-198749.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction mo-198749.R1.H2.R1.H3.R1
-- Credit: @tanaeem-moosa

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1.H2 := by
  intro n hn a b ⟨d, hd0, hstep⟩
  let G : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n)))
  have haG : a ∈ G := Subgroup.subset_closure (by simp)
  have hbG : b ∈ G := Subgroup.subset_closure (by simp)
  have hreach : ∀ k : ℕ, ∀ i : Fin n, d i = k → ∃ g : G, g • (⟨0, hn⟩ : Fin n) = i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      by_cases h0 : i.val = 0
      · refine ⟨1, ?_⟩
        rw [one_smul]
        exact Fin.ext h0.symm
      · obtain ⟨j, hjlt, hjab⟩ := hstep i h0
        obtain ⟨g, hg⟩ := ih (d j) (hi ▸ hjlt) j rfl
        rcases hjab with rfl | rfl
        · refine ⟨⟨a, haG⟩ * g, ?_⟩
          rw [mul_smul, hg]
          rfl
        · refine ⟨⟨b, hbG⟩ * g, ?_⟩
          rw [mul_smul, hg]
          rfl
  refine ⟨fun x y => ?_⟩
  obtain ⟨gx, hgx⟩ := hreach (d x) x rfl
  obtain ⟨gy, hgy⟩ := hreach (d y) y rfl
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hgx, inv_smul_smul, hgy]
