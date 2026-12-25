import OMAReductions.R_mo_326372_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Step mo-326372.R1.H3.R1.H2.R1.H4.R1.H2: permutation reduction for asymptotically discrete ultrafilters

namespace Mo326372H2

open OMA.S_mo_326372

private noncomputable def equivNatOfInfinite (S : Set ℕ) (hS : S.Infinite) : ℕ ≃ ↥S := by
  classical
  let f : ℕ → ↥S := fun k => ⟨Nat.nth (· ∈ S) k, Nat.nth_mem_of_infinite hS k⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hval : Nat.nth (· ∈ S) a = Nat.nth (· ∈ S) b := congrArg Subtype.val hab
    exact (Nat.nth_strictMono hS).injective hval
  · intro ⟨x, hx⟩
    refine ⟨Nat.count (· ∈ S) x, Subtype.ext ?_⟩
    exact Nat.nth_count hx

private lemma exists_mem_infinite_diff {𝒰 : Ultrafilter ℕ}
    (hfree : (𝒰 : Filter ℕ) ≤ Filter.cofinite) {A : Set ℕ} (hA : A ∈ 𝒰) :
    ∃ B ∈ 𝒰, B ⊆ A ∧ (A \ B).Infinite := by
  have hA_inf : A.Infinite := by
    by_contra hfin
    have hcompl : Aᶜ ∈ 𝒰 := hfree (Set.Finite.compl_mem_cofinite (Set.not_infinite.mp hfin))
    have hempty : A ∩ Aᶜ ∈ 𝒰 := Filter.inter_mem hA hcompl
    rw [Set.inter_compl_self] at hempty
    exact 𝒰.neBot.ne (Filter.empty_mem_iff_bot.mp hempty)
  let A₁ : Set ℕ := Set.range (fun k : ℕ => Nat.nth (· ∈ A) (2 * k))
  let A₂ : Set ℕ := A \ A₁
  have hA₁_sub : A₁ ⊆ A := by
    rintro _ ⟨k, rfl⟩
    exact Nat.nth_mem_of_infinite hA_inf (2 * k)
  have hA₁_inf : A₁.Infinite := by
    refine Set.infinite_range_of_injective ?_
    intro a b hab
    have := (Nat.nth_strictMono hA_inf).injective hab
    omega
  have hA₂_inf : A₂.Infinite := by
    have hsub : Set.range (fun k : ℕ => Nat.nth (· ∈ A) (2 * k + 1)) ⊆ A₂ := by
      rintro _ ⟨k, rfl⟩
      refine ⟨Nat.nth_mem_of_infinite hA_inf (2 * k + 1), ?_⟩
      rintro ⟨j, hj⟩
      have := (Nat.nth_strictMono hA_inf).injective hj
      omega
    refine (Set.infinite_range_of_injective ?_).mono hsub
    intro a b hab
    have := (Nat.nth_strictMono hA_inf).injective hab
    omega
  have hunion : A₁ ∪ A₂ = A := Set.union_sdiff_cancel hA₁_sub
  rcases 𝒰.union_mem_iff.mp (hunion.symm ▸ hA) with h1 | h2
  · exact ⟨A₁, h1, hA₁_sub, hA₂_inf⟩
  · refine ⟨A₂, h2, Set.sdiff_subset, ?_⟩
    have hsub : A₁ ⊆ A \ A₂ := fun x hx => ⟨hA₁_sub hx, fun h => h.2 hx⟩
    exact hA₁_inf.mono hsub

private lemma exists_perm_agree {B : Set ℕ} {g : ℕ → ℕ}
    (hinj : Set.InjOn g B) (hBc : Bᶜ.Infinite) (hgBc : (g '' B)ᶜ.Infinite) :
    ∃ σ : Equiv.Perm ℕ, ∀ n ∈ B, σ n = g n := by
  classical
  let eB : ↥B ≃ ↥(g '' B) := by
    refine Equiv.ofBijective (fun x => ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩) ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let eC : ↥Bᶜ ≃ ↥(g '' B)ᶜ :=
    (equivNatOfInfinite Bᶜ hBc).symm.trans (equivNatOfInfinite (g '' B)ᶜ hgBc)
  let σ : Equiv.Perm ℕ :=
    (Equiv.Set.sumCompl B).symm.trans ((Equiv.sumCongr eB eC).trans (Equiv.Set.sumCompl (g '' B)))
  refine ⟨σ, fun n hn => ?_⟩
  change ((Equiv.Set.sumCompl (g '' B))
    ((Equiv.sumCongr eB eC) ((Equiv.Set.sumCompl B).symm n))) = g n
  have hsum : (Equiv.Set.sumCompl B).symm n = Sum.inl ⟨n, hn⟩ := by
    apply (Equiv.Set.sumCompl B).injective
    simp
  rw [hsum]
  rfl

private lemma isAsymptoticallyDiscrete_neg {D : Set ℤ} (hD : IsAsymptoticallyDiscrete D) :
    IsAsymptoticallyDiscrete ((fun x : ℤ => -x) '' D) := by
  intro r
  rcases hD r with ⟨B, hBfin, hB⟩
  refine ⟨(fun x : ℤ => -x) '' B, hBfin.image _, ?_⟩
  rintro _ ⟨⟨x, hxD, rfl⟩, hxB⟩ _ ⟨⟨y, hyD, rfl⟩, hyB⟩ hne
  have hxnot : x ∉ B := fun h => hxB ⟨x, h, rfl⟩
  have hynot : y ∉ B := fun h => hyB ⟨y, h, rfl⟩
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have hdist := hB x ⟨hxD, hxnot⟩ y ⟨hyD, hynot⟩ hxy
  have habs : |-x - -y| = |x - y| := by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  rwa [habs]

private lemma isAsymptoticallyDiscrete_subset {D₁ D₂ : Set ℤ}
    (hsub : D₁ ⊆ D₂) (hD₂ : IsAsymptoticallyDiscrete D₂) :
    IsAsymptoticallyDiscrete D₁ := by
  intro r
  rcases hD₂ r with ⟨B, hBfin, hB⟩
  exact ⟨B, hBfin, fun x hx y hy hne =>
    hB x ⟨hsub hx.1, hx.2⟩ y ⟨hsub hy.1, hy.2⟩ hne⟩

end Mo326372H2

open Mo326372H2 OMA.S_mo_326372 in
theorem OMA.solution : OMA.R_mo_326372_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro 𝒰 hfree hperm f hf_inj
  let Apos : Set ℕ := {n | 0 ≤ f n}
  let Aneg : Set ℕ := {n | f n < 0}
  have hunion : Apos ∪ Aneg = Set.univ := by
    ext n
    simp [Apos, Aneg, le_or_gt]
  let g : ℕ → ℕ := fun n => (f n).natAbs
  rcases 𝒰.union_mem_iff.mp (hunion.symm ▸ Filter.univ_mem) with hpos | hneg
  · obtain ⟨B, hB_mem, hB_sub, hAB_inf⟩ := exists_mem_infinite_diff hfree hpos
    have hg_inj_A : Set.InjOn g Apos := by
      intro x hx y hy hxy
      apply hf_inj
      have hx0 : 0 ≤ f x := hx
      have hy0 : 0 ≤ f y := hy
      change (f x).natAbs = (f y).natAbs at hxy
      omega
    have hBc_inf : Bᶜ.Infinite := hAB_inf.mono (fun x hx => hx.2)
    have hgBc_inf : (g '' B)ᶜ.Infinite := by
      have hsub : g '' (Apos \ B) ⊆ (g '' B)ᶜ := by
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hgb⟩
        exact ha.2 (hg_inj_A (hB_sub hb) ha.1 hgb ▸ hb)
      have hinj_diff : Set.InjOn g (Apos \ B) := hg_inj_A.mono Set.sdiff_subset
      exact (hAB_inf.image hinj_diff).mono hsub
    obtain ⟨σ, hσ⟩ := exists_perm_agree (hg_inj_A.mono hB_sub) hBc_inf hgBc_inf
    obtain ⟨U, hU_mem, hU_ad⟩ := hperm σ
    refine ⟨U ∩ B, Filter.inter_mem hU_mem hB_mem, ?_⟩
    apply isAsymptoticallyDiscrete_subset _ hU_ad
    rintro _ ⟨n, ⟨hnU, hnB⟩, rfl⟩
    refine ⟨n, hnU, ?_⟩
    dsimp only
    rw [hσ n hnB]
    have h0 : 0 ≤ f n := hB_sub hnB
    change ((f n).natAbs : ℤ) = f n
    omega
  · obtain ⟨B, hB_mem, hB_sub, hAB_inf⟩ := exists_mem_infinite_diff hfree hneg
    have hg_inj_A : Set.InjOn g Aneg := by
      intro x hx y hy hxy
      apply hf_inj
      have hx0 : f x < 0 := hx
      have hy0 : f y < 0 := hy
      change (f x).natAbs = (f y).natAbs at hxy
      omega
    have hBc_inf : Bᶜ.Infinite := hAB_inf.mono (fun x hx => hx.2)
    have hgBc_inf : (g '' B)ᶜ.Infinite := by
      have hsub : g '' (Aneg \ B) ⊆ (g '' B)ᶜ := by
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hgb⟩
        exact ha.2 (hg_inj_A (hB_sub hb) ha.1 hgb ▸ hb)
      have hinj_diff : Set.InjOn g (Aneg \ B) := hg_inj_A.mono Set.sdiff_subset
      exact (hAB_inf.image hinj_diff).mono hsub
    obtain ⟨σ, hσ⟩ := exists_perm_agree (hg_inj_A.mono hB_sub) hBc_inf hgBc_inf
    obtain ⟨U, hU_mem, hU_ad⟩ := hperm σ
    refine ⟨U ∩ B, Filter.inter_mem hU_mem hB_mem, ?_⟩
    apply isAsymptoticallyDiscrete_subset _ (isAsymptoticallyDiscrete_neg hU_ad)
    rintro _ ⟨n, ⟨hnU, hnB⟩, rfl⟩
    refine ⟨(σ n : ℤ), ⟨n, hnU, rfl⟩, ?_⟩
    rw [hσ n hnB]
    have h0 : f n < 0 := hB_sub hnB
    change -((f n).natAbs : ℤ) = f n
    omega
