import OMAReductions.R_mo_407222_R1_H4_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.CauSeqFilter

-- Step mo-407222.R1.H4.R1.H4: hypothesis H4 of reduction mo-407222.R1.H4.R1
-- Credit: @tanaeem-moosa
-- H4 := ¬ DeterminedByCorners .cell
-- Proof: 100% rational zero-sqrt(3) counterexample (unit square grid vs brick/triangle half-planes)
-- at k = 1000, using R-ball Cauchy convergence and L >= 3 simple-path tail bounds.

namespace MO407222_H4

open Filter Set Finset OMA.S_mo_407222
open scoped BigOperators Classical ENNReal Topology

/-! ## Section 1: Generic finite-graph expectation bounds for cell sampling -/

section GraphBounds

variable {V : Type} [Fintype V]

/-- Uniform probability average of a real-valued function on `k`-colorings. -/
noncomputable def colorExp (k : ℕ) (f : (V → Fin k) → ℝ) : ℝ :=
  (∑ c : V → Fin k, f c) / (k : ℝ) ^ Fintype.card V

private lemma colorExp_mono {k : ℕ} {f g : (V → Fin k) → ℝ} (h : ∀ c, f c ≤ g c) :
    colorExp k f ≤ colorExp k g := by
  unfold colorExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => h c) (by positivity)

private lemma colorExp_add {k : ℕ} (f g : (V → Fin k) → ℝ) :
    colorExp k (fun c => f c + g c) = colorExp k f + colorExp k g := by
  unfold colorExp
  rw [Finset.sum_add_distrib, add_div]

private lemma colorExp_sub {k : ℕ} (f g : (V → Fin k) → ℝ) :
    colorExp k (fun c => f c - g c) = colorExp k f - colorExp k g := by
  unfold colorExp
  rw [Finset.sum_sub_distrib, sub_div]

private lemma colorExp_const {k : ℕ} (hk : 0 < k) (a : ℝ) :
    colorExp (V := V) k (fun _ => a) = a := by
  unfold colorExp
  have hkpos : (0 : ℝ) < (k : ℝ) ^ Fintype.card V := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [ne_of_gt hkpos]

private lemma colorExp_sum {ι : Type*} (s : Finset ι) {k : ℕ} (f : ι → (V → Fin k) → ℝ) :
    colorExp k (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, colorExp k (f i) := by
  unfold colorExp
  rw [Finset.sum_comm, Finset.sum_div]

/-- Probability that a coloring is constant on a nonempty finset `S` of vertices. -/
private lemma colorExp_allEq {k : ℕ} (hk : 0 < k) (S : Finset V) (hS : S.Nonempty) :
    colorExp (V := V) k (fun c => if ∀ u ∈ S, ∀ v ∈ S, c u = c v then (1 : ℝ) else 0) =
      ((k : ℝ) ^ (S.card - 1))⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ Fintype.card V := by positivity
  obtain ⟨v0, hv0⟩ := hS
  have hcond : ∀ c : V → Fin k,
      (∀ u ∈ S, ∀ v ∈ S, c u = c v) ↔ ∀ u ∈ S, c u = c v0 := by
    intro c
    exact ⟨fun h u hu => h u hu v0 hv0, fun h u hu v hv => (h u hu).trans (h v hv).symm⟩
  simp_rw [hcond]
  have hcard : Fintype.card {c : V → Fin k // ∀ u ∈ S, c u = c v0} =
      k ^ (Fintype.card V - S.card + 1) := by
    let e : {c : V → Fin k // ∀ u ∈ S, c u = c v0} ≃
        (({x : V // x ∉ S} → Fin k) × Fin k) :=
      { toFun := fun c => (fun x => c.1 x.1, c.1 v0)
        invFun := fun p => ⟨fun x => if hx : x ∈ S then p.2 else p.1 ⟨x, hx⟩, by
          intro u hu
          simp [hu, hv0]⟩
        left_inv := fun c => by
          apply Subtype.ext; funext x
          by_cases hx : x ∈ S
          · simp [hx, c.2 x hx]
          · simp [hx]
        right_inv := fun p => by
          ext
          · simp [‹{x : V // x ∉ S}›.2]
          · simp [hv0] }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hcomp : Fintype.card {x : V // x ∉ S} = Fintype.card V - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcomp, ← pow_succ]
  unfold colorExp
  have hsum : (∑ c : V → Fin k, if ∀ u ∈ S, c u = c v0 then (1 : ℝ) else 0) =
      (Fintype.card {c : V → Fin k // ∀ u ∈ S, c u = c v0} : ℝ) := by
    simp [Fintype.card_subtype, Finset.sum_boole]
  rw [hsum, hcard]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v0, hv0⟩
  have hexp : Fintype.card V = (Fintype.card V - S.card + 1) + (S.card - 1) := by omega
  push_cast
  conv_rhs => rw []
  have hkr : (k : ℝ) ≠ 0 := by positivity
  rw [hexp, pow_add]
  field_simp [hkr]
  rw [← pow_succ, ← pow_add]; congr 1; omega

/-- `meanOverColors .cell G k` equals the average over `v : V` of `colorExp k (cellsInCluster)`. -/
private lemma meanOverColors_cell_eq (G : SimpleGraph V) (k : ℕ) :
    (meanOverColors .cell G k : ℝ) =
      (∑ v : V, colorExp k (fun c => (cellsInCluster (monoGraph G c) v : ℝ))) / Fintype.card V := by
  unfold meanOverColors meanInGraph colorExp
  push_cast
  simp_rw [Finset.sum_div, div_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro c _
  ring

/-- A pair `(v, w)` is monochromatic-reachable in `H` iff `∃` a simple (`IsPath`) walk in `H`. -/
private lemma reachable_iff_exists_path (H : SimpleGraph V) (v w : V) :
    H.Reachable v w ↔ ∃ p : H.Walk v w, p.IsPath := by
  constructor
  · intro h; obtain ⟨p⟩ := h; exact ⟨p.toPath.1, p.toPath.2⟩
  · rintro ⟨p, _⟩; exact ⟨p⟩

/-- A `G`-path of length `L` with all vertices of the same color under `c`. -/
private def monoPath (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    {v w : V} (p : G.Walk v w) : Prop :=
  ∀ u ∈ p.support, c u = c v

private lemma monoPath_of_monoWalk {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    {v w : V} (p : (monoGraph G c).Walk v w) :
    monoPath G c (p.map (⟨id, fun h => h.1⟩ : monoGraph G c →g G)) := by
  induction p with
  | nil => intro u hu; simp at hu; subst hu; rfl
  | @cons a b d hab rest ih =>
    intro u hu
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · rfl
    · exact (ih u hu').trans hab.2.symm

/-- Probability that a simple `G`-path of length `L` is monochromatic is `k^(-L)`. -/
private lemma colorExp_monoPath (G : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    {v w : V} (p : G.Walk v w) (hp : p.IsPath) :
    colorExp k (fun c => if monoPath G c p then (1 : ℝ) else 0) = ((k : ℝ) ^ p.length)⁻¹ := by
  let S : Finset V := p.support.toFinset
  have hS_ne : S.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  have hS_card : S.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  have heq : ∀ c : V → Fin k,
      monoPath G c p ↔ ∀ x ∈ S, ∀ y ∈ S, c x = c y := by
    intro c
    constructor
    · intro h x hx y hy
      exact (h x (List.mem_toFinset.mp hx)).trans (h y (List.mem_toFinset.mp hy)).symm
    · intro h u hu
      exact h u (List.mem_toFinset.mpr hu) v (List.mem_toFinset.mpr p.start_mem_support)
  simp_rw [heq]
  rw [colorExp_allEq hk S hS_ne, hS_card]
  simp

private noncomputable def walkLenStep (G : SimpleGraph V) (v : V) (L : ℕ) :
    ∀ {w : V} (q : G.Walk w v), q.length = L + 1 →
      Σ q' : {p : Σ w : V, G.Walk v w // p.2.length = L}, G.neighborFinset q'.1.1 :=
  fun {w} q hq => match q with
    | .nil => by simp at hq
    | .cons (v := u) hwu rest =>
      ⟨⟨⟨u, rest.reverse⟩, by
        simp only [SimpleGraph.Walk.length_reverse]
        simp only [SimpleGraph.Walk.length_cons] at hq; omega⟩,
       ⟨w, (G.mem_neighborFinset u w).mpr hwu.symm⟩⟩

private lemma walkLenStep_inj (G : SimpleGraph V) (v : V) (L : ℕ)
    {w1 w2 : V} (q1 : G.Walk w1 v) (q2 : G.Walk w2 v)
    (h1 : q1.length = L + 1) (h2 : q2.length = L + 1)
    (heq : walkLenStep G v L q1 h1 = walkLenStep G v L q2 h2) : w1 = w2 ∧ HEq q1 q2 := by
  cases q1 with
  | nil => simp at h1
  | @cons _ u1 _ hwu1 rest1 =>
    cases q2 with
    | nil => simp at h2
    | @cons _ u2 _ hwu2 rest2 =>
      simp only [walkLenStep, Sigma.mk.inj_iff, Subtype.mk.injEq] at heq
      obtain ⟨hq, hw_heq⟩ := heq
      have hu_eq : u1 = u2 := hq.1
      subst hu_eq
      have hr_eq : rest1 = rest2 :=
        SimpleGraph.Walk.reverse_injective (by simpa using eq_of_heq hq.2)
      subst hr_eq
      have hw_eq : w1 = w2 := congrArg Subtype.val (eq_of_heq hw_heq)
      subst hw_eq
      exact ⟨rfl, HEq.rfl⟩

private lemma finite_walkLen (G : SimpleGraph V) (v : V) :
    ∀ L : ℕ, Finite {p : Σ w : V, G.Walk v w // p.2.length = L}
  | 0 => by
    haveI : Subsingleton {p : Σ w : V, G.Walk v w // p.2.length = 0} := by
      constructor
      rintro ⟨⟨w1, p1⟩, h1⟩ ⟨⟨w2, p2⟩, h2⟩
      cases p1 with
      | nil => cases p2 with | nil => rfl | cons _ _ => simp at h2
      | cons _ _ => simp at h1
    exact Finite.of_subsingleton
  | L + 1 => by
    haveI := finite_walkLen G v L
    let f : {p : Σ w : V, G.Walk v w // p.2.length = L + 1} →
        Σ q : {p : Σ w : V, G.Walk v w // p.2.length = L}, G.neighborFinset q.1.1 :=
      fun ⟨⟨_, p⟩, hlen⟩ => walkLenStep G v L p.reverse (by simpa [SimpleGraph.Walk.length_reverse] using hlen)
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨w1, p1⟩, h1⟩ ⟨⟨w2, p2⟩, h2⟩ heq
      obtain ⟨hw, hr⟩ := walkLenStep_inj G v L p1.reverse p2.reverse _ _ heq
      subst hw
      have hp_eq : p1 = p2 := SimpleGraph.Walk.reverse_injective (eq_of_heq hr)
      subst hp_eq; rfl
    exact Finite.of_injective f hf_inj

private noncomputable instance instFintypeWalkLen (G : SimpleGraph V) (v : V) (L : ℕ) :
    Fintype {p : Σ w : V, G.Walk v w // p.2.length = L} :=
  @Fintype.ofFinite _ (finite_walkLen G v L)

private noncomputable instance instFintypePathLen (G : SimpleGraph V) (v : V) (L : ℕ) :
    Fintype {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath} :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath} =>
      (⟨p.1, p.2.1⟩ : {p : Σ w : V, G.Walk v w // p.2.length = L}))
    (by rintro ⟨p1, h1⟩ ⟨p2, h2⟩ h; cases h; rfl))

private noncomputable instance instFintypePathLenTo (G : SimpleGraph V) (v w : V) (L : ℕ) :
    Fintype {p : G.Walk v w // p.length = L ∧ p.IsPath} :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun p : {p : G.Walk v w // p.length = L ∧ p.IsPath} =>
      (⟨⟨w, p.1⟩, p.2⟩ : {p : Σ u : V, G.Walk v u // p.2.length = L ∧ p.2.IsPath}))
    (by rintro ⟨p1, h1⟩ ⟨p2, h2⟩ h; simp only [Subtype.mk.injEq, Sigma.mk.inj_iff] at h; cases eq_of_heq h.2; rfl))

/-- Simple paths starting at `v` of length `L` are represented by tuples `(u, p, hp)`
in a finite type bounded by `Δ^L`. -/
private lemma card_paths_length_le (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ u : V, (G.neighborFinset u).card ≤ Δ) (v : V) :
    ∀ L : ℕ, Fintype.card {p : Σ w : V, G.Walk v w // p.2.length = L} ≤ Δ ^ L := by
  intro L
  induction L with
  | zero =>
    have hsub : Subsingleton {p : Σ w : V, G.Walk v w // p.2.length = 0} := by
      constructor
      rintro ⟨⟨w1, p1⟩, h1⟩ ⟨⟨w2, p2⟩, h2⟩
      cases p1 with
      | nil =>
        cases p2 with
        | nil => rfl
        | cons _ _ => simp at h2
      | cons _ _ => simp at h1
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ L ih =>
    let f : {p : Σ w : V, G.Walk v w // p.2.length = L + 1} →
        Σ q : {p : Σ w : V, G.Walk v w // p.2.length = L}, G.neighborFinset q.1.1 :=
      fun ⟨⟨_, p⟩, hlen⟩ => walkLenStep G v L p.reverse (by simpa [SimpleGraph.Walk.length_reverse] using hlen)
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨w1, p1⟩, h1⟩ ⟨⟨w2, p2⟩, h2⟩ heq
      obtain ⟨hw, hr⟩ := walkLenStep_inj G v L p1.reverse p2.reverse _ _ heq
      subst hw
      have hp_eq : p1 = p2 := SimpleGraph.Walk.reverse_injective (eq_of_heq hr)
      subst hp_eq; rfl
    calc Fintype.card {p : Σ w : V, G.Walk v w // p.2.length = L + 1}
        ≤ Fintype.card (Σ q : {p : Σ w : V, G.Walk v w // p.2.length = L}, G.neighborFinset q.1.1) :=
          Fintype.card_le_of_injective f hf_inj
      _ = ∑ q : {p : Σ w : V, G.Walk v w // p.2.length = L}, (G.neighborFinset q.1.1).card := by
          rw [Fintype.card_sigma]; apply Finset.sum_congr rfl; intro q _; exact Fintype.card_coe _
      _ ≤ ∑ _q : {p : Σ w : V, G.Walk v w // p.2.length = L}, Δ :=
          Finset.sum_le_sum fun q _ => hΔ q.1.1
      _ = Fintype.card {p : Σ w : V, G.Walk v w // p.2.length = L} * Δ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ Δ ^ L * Δ := Nat.mul_le_mul_right Δ ih
      _ = Δ ^ (L + 1) := by rw [pow_succ]

/-- Sum of probabilities of all monochromatic walks of length `L` starting at `v`
is bounded by `(Δ / k)^L`. Actually even simpler: bound `cellsInCluster` tail by `∑_{L=R}^{|V|} (Δ/k)^L`. -/
private lemma colorExp_long_path_sum (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ u : V, (G.neighborFinset u).card ≤ Δ) {k : ℕ} (hk : Δ < k) (v : V) (R : ℕ) :
    colorExp k (fun c => ∑ L ∈ Finset.Ico R (Fintype.card V),
      ∑ p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath},
        if monoPath G c p.1.2 then (1 : ℝ) else 0) ≤
      ((Δ : ℝ) / k) ^ R / (1 - (Δ : ℝ) / k) := by
  have hkpos : 0 < k := by omega
  have hq0 : (0 : ℝ) ≤ (Δ : ℝ) / k := by positivity
  have hq1 : (Δ : ℝ) / k < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hk
  have h1mq : 0 < 1 - (Δ : ℝ) / k := sub_pos.mpr hq1
  rw [colorExp_sum]
  calc ∑ L ∈ Finset.Ico R (Fintype.card V),
        colorExp k (fun c => ∑ p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath},
          if monoPath G c p.1.2 then (1 : ℝ) else 0)
      ≤ ∑ L ∈ Finset.Ico R (Fintype.card V), ((Δ : ℝ) / k) ^ L := by
        apply Finset.sum_le_sum
        intro L _
        rw [colorExp_sum]
        calc ∑ p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath},
              colorExp k (fun c => if monoPath G c p.1.2 then (1 : ℝ) else 0)
            = ∑ _p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath},
                ((k : ℝ) ^ L)⁻¹ := by
              apply Finset.sum_congr rfl
              intro p _
              rw [colorExp_monoPath G hkpos p.1.2 p.2.2, p.2.1]
          _ = (Fintype.card {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath} : ℝ) *
                ((k : ℝ) ^ L)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (Δ ^ L : ℝ) * ((k : ℝ) ^ L)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hinj : Function.Injective
                  (fun p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath} =>
                    (⟨p.1, p.2.1⟩ : {p : Σ w : V, G.Walk v w // p.2.length = L})) := by
                rintro ⟨p1, h1⟩ ⟨p2, h2⟩ heq
                cases heq; rfl
              have hc : Fintype.card {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath} ≤
                  Δ ^ L := (Fintype.card_le_of_injective _ hinj).trans (card_paths_length_le G Δ hΔ v L)
              exact_mod_cast hc
          _ = ((Δ : ℝ) / k) ^ L := by rw [div_pow, div_eq_mul_inv]
    _ ≤ ((Δ : ℝ) / k) ^ R / (1 - (Δ : ℝ) / k) := by
        have hgeom := geom_sum_Ico_le_of_lt_one (n := Fintype.card V) (m := R) hq0 hq1
        exact hgeom

/-- Every path in a finite graph has length `< Fintype.card V`. -/
private lemma path_length_lt_card (G : SimpleGraph V) {v w : V} (p : G.Walk v w) (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hle : p.support.length ≤ Fintype.card V := by
    calc p.support.length = p.support.toFinset.card :=
          (List.toFinset_card_of_nodup hp.support_nodup).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  rw [SimpleGraph.Walk.length_support] at hle
  omega

/-- Indicator of `v` reaching `w` via a monochromatic path of length `< R`. -/
private noncomputable def reachLT (G : SimpleGraph V) {k : ℕ} (R : ℕ) (v w : V) (c : V → Fin k) : ℝ :=
  if ∃ p : G.Walk v w, p.length < R ∧ p.IsPath ∧ monoPath G c p then 1 else 0

/-- Truncated cluster size counting only vertices reachable by a monochromatic path of length `< R`. -/
private noncomputable def truncCluster (G : SimpleGraph V) {k : ℕ} (R : ℕ) (v : V) (c : V → Fin k) : ℝ :=
  ∑ w : V, reachLT G R v w c

private lemma cellsInCluster_eq_sum_ind (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) (v : V) :
    (cellsInCluster (monoGraph G c) v : ℝ) =
      ∑ w : V, if (monoGraph G c).Reachable v w then (1 : ℝ) else 0 := by
  unfold cellsInCluster
  have hset : ((monoGraph G c).connectedComponentMk v).supp =
      {w : V | (monoGraph G c).Reachable v w} := by
    ext w
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  rw [hset]
  have hfin : ({w : V | (monoGraph G c).Reachable v w} : Set V).ncard =
      (Finset.univ.filter fun w : V => (monoGraph G c).Reachable v w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w; simp
  rw [hfin]
  simp [Finset.sum_boole]

private lemma monoReach_of_monoPath {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    {a b : V} (p : G.Walk a b) (hmp : monoPath G c p) : (monoGraph G c).Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hy : c y = c x := hmp y (by simp)
    exact (SimpleGraph.Adj.reachable (show (monoGraph G c).Adj x y from ⟨hxy, hy.symm⟩)).trans
      (ih fun u hu => (hmp u (by simp [hu])).trans hy.symm)

private lemma truncCluster_le_cells (G : SimpleGraph V) {k : ℕ} (R : ℕ) (v : V) (c : V → Fin k) :
    truncCluster G R v c ≤ (cellsInCluster (monoGraph G c) v : ℝ) := by
  rw [cellsInCluster_eq_sum_ind]
  apply Finset.sum_le_sum
  intro w _
  unfold reachLT
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨p, _, _, hmp⟩ := h1; exact absurd (monoReach_of_monoPath p hmp) h2
  · norm_num
  · exact le_rfl

private lemma cells_sub_trunc_le_long_paths (G : SimpleGraph V) {k : ℕ} (R : ℕ) (v : V) (c : V → Fin k) :
    (cellsInCluster (monoGraph G c) v : ℝ) - truncCluster G R v c ≤
      ∑ L ∈ Finset.Ico R (Fintype.card V),
        ∑ p : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath},
          if monoPath G c p.1.2 then (1 : ℝ) else 0 := by
  rw [cellsInCluster_eq_sum_ind, truncCluster, ← Finset.sum_sub_distrib]
  -- Each w with reachable and not reachLT contributes 1 and has a simple mono path of length >= R
  have hbound : ∑ w : V, ((if (monoGraph G c).Reachable v w then (1 : ℝ) else 0) - reachLT G R v w c) ≤
      ∑ w : V, ∑ L ∈ Finset.Ico R (Fintype.card V),
        ∑ p : {p : G.Walk v w // p.length = L ∧ p.IsPath},
          if monoPath G c p.1 then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro w _
    by_cases hreach : (monoGraph G c).Reachable v w
    · by_cases hlt : ∃ p : G.Walk v w, p.length < R ∧ p.IsPath ∧ monoPath G c p
      · have : reachLT G R v w c = 1 := if_pos hlt
        rw [if_pos hreach, this, sub_self]
        positivity
      · have : reachLT G R v w c = 0 := if_neg hlt
        rw [if_pos hreach, this, sub_zero]
        obtain ⟨q, hqp⟩ := (reachable_iff_exists_path (monoGraph G c) v w).mp hreach
        let p0 : G.Walk v w := q.map (⟨id, fun h => h.1⟩ : monoGraph G c →g G)
        have hp0_path : p0.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          simpa [p0] using hqp.support_nodup
        have hp0_mono : monoPath G c p0 := monoPath_of_monoWalk q
        have hlen_ge : R ≤ p0.length := by
          by_contra hc
          exact hlt ⟨p0, by omega, hp0_path, hp0_mono⟩
        have hlen_lt : p0.length < Fintype.card V := path_length_lt_card G p0 hp0_path
        have h1 : (1 : ℝ) ≤ ∑ p : {p : G.Walk v w // p.length = p0.length ∧ p.IsPath},
            if monoPath G c p.1 then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = if monoPath G c p0 then 1 else 0 := (if_pos hp0_mono).symm
            _ ≤ ∑ p : {p : G.Walk v w // p.length = p0.length ∧ p.IsPath},
                  if monoPath G c p.1 then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun p : {p : G.Walk v w // p.length = p0.length ∧ p.IsPath} =>
                if monoPath G c p.1 then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num)
                (Finset.mem_univ (⟨p0, rfl, hp0_path⟩ : {p : G.Walk v w // p.length = p0.length ∧ p.IsPath}))
        calc (1 : ℝ) ≤ ∑ p : {p : G.Walk v w // p.length = p0.length ∧ p.IsPath},
              if monoPath G c p.1 then (1 : ℝ) else 0 := h1
          _ ≤ ∑ L ∈ Finset.Ico R (Fintype.card V),
                ∑ p : {p : G.Walk v w // p.length = L ∧ p.IsPath},
                  if monoPath G c p.1 then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun L => ∑ p : {p : G.Walk v w // p.length = L ∧ p.IsPath},
              if monoPath G c p.1 then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (Finset.mem_Ico.mpr ⟨hlen_ge, hlen_lt⟩)
    · have : reachLT G R v w c = 0 := if_neg fun ⟨p, _, _, hmp⟩ => hreach (monoReach_of_monoPath p hmp)
      rw [if_neg hreach, this, sub_zero]
      positivity
  refine hbound.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  -- Reindex Sigma over w
  let e : {p : Σ w : V, G.Walk v w // p.2.length = L ∧ p.2.IsPath} ≃
      Σ w : V, {p : G.Walk v w // p.length = L ∧ p.IsPath} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  refine (Fintype.sum_sigma (fun x : Σ w : V, {p : G.Walk v w // p.length = L ∧ p.IsPath} =>
    if monoPath G c x.2.1 then (1 : ℝ) else 0)).symm.trans ?_
  exact Fintype.sum_equiv e.symm
    (fun p => if monoPath G c p.2.1 then (1 : ℝ) else 0)
    (fun p => if monoPath G c p.1.2 then (1 : ℝ) else 0)
    (fun _ => rfl)

/-- Tail bound: `0 ≤ E[|C(v)|] - E[truncCluster R v] ≤ (Δ/k)^R / (1 - Δ/k)`. -/
private lemma colorExp_trunc_bounds (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ u : V, (G.neighborFinset u).card ≤ Δ) {k : ℕ} (hk : Δ < k) (v : V) (R : ℕ) :
    0 ≤ colorExp k (fun c => (cellsInCluster (monoGraph G c) v : ℝ)) -
        colorExp k (truncCluster G R v) ∧
    colorExp k (fun c => (cellsInCluster (monoGraph G c) v : ℝ)) -
        colorExp k (truncCluster G R v) ≤
      ((Δ : ℝ) / k) ^ R / (1 - (Δ : ℝ) / k) := by
  rw [← colorExp_sub]
  refine ⟨?_, ?_⟩
  · have h := colorExp_mono (k := k) fun c => sub_nonneg.mpr (truncCluster_le_cells G R v c)
    simpa [colorExp] using h
  · exact (colorExp_mono fun c => cells_sub_trunc_le_long_paths G R v c).trans
      (colorExp_long_path_sum G Δ hΔ hk v R)

/-- Trivial global upper bound on `E[|C(v)|]`: `1 + Δ / (k - Δ)`. -/
private lemma colorExp_cells_le (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ u : V, (G.neighborFinset u).card ≤ Δ) {k : ℕ} (hk : Δ < k) (v : V) :
    colorExp k (fun c => (cellsInCluster (monoGraph G c) v : ℝ)) ≤
      1 / (1 - (Δ : ℝ) / k) := by
  have ht := (colorExp_trunc_bounds G Δ hΔ hk v 0).2
  have hzero : truncCluster G 0 v = (fun _ : V → Fin k => (0 : ℝ)) := by
    funext c; unfold truncCluster reachLT; simp
  rw [hzero, colorExp_const (by omega), sub_zero, pow_zero] at ht
  exact ht

/-- For `R = 3`, `truncCluster G 3 v` equals `1 + ∑_{u~v} 1[c(u)=c(v)] + ∑_{d=2} 1[∃ v-u-w mono]`. -/
private noncomputable def commonNbrs (G : SimpleGraph V) (v w : V) : Finset V :=
  G.neighborFinset v ∩ G.neighborFinset w

private noncomputable def distTwoSet (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter fun w : V => w ≠ v ∧ ¬ G.Adj v w ∧ (commonNbrs G v w).Nonempty

private noncomputable def p2Count (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ w ∈ distTwoSet G v, (commonNbrs G v w).card

private lemma p2Count_eq_nbr_sum (G : SimpleGraph V) (v : V) :
    p2Count G v = ∑ u ∈ G.neighborFinset v,
      ((G.neighborFinset u).card - 1 - (G.neighborFinset v ∩ G.neighborFinset u).card) := by
  unfold p2Count
  have h1 : ∑ w ∈ distTwoSet G v, (commonNbrs G v w).card =
      ∑ w ∈ distTwoSet G v, ∑ u ∈ G.neighborFinset v, if G.Adj u w then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro w _
    have : commonNbrs G v w = (G.neighborFinset v).filter (fun u => G.Adj u w) := by
      ext u; simp [commonNbrs, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    rw [this, Finset.sum_boole, Nat.cast_id]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have hfilt : (distTwoSet G v).filter (fun w => G.Adj u w) =
      (G.neighborFinset u) \ (insert v (G.neighborFinset v ∩ G.neighborFinset u)) := by
    apply Finset.ext; intro w
    simp only [Finset.mem_filter, distTwoSet, Finset.mem_univ, true_and, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_inter, not_or, not_and]
    constructor
    · rintro ⟨⟨hne, hna, _⟩, huw⟩
      exact ⟨huw, hne, fun h => absurd h hna⟩
    · rintro ⟨huw, hne, hna⟩
      have hnv : ¬ G.Adj v w := fun h => hna h huw
      exact ⟨⟨hne, hnv, ⟨u, by simp [commonNbrs, huv, SimpleGraph.mem_neighborFinset, huw.symm]⟩⟩, huw⟩
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt]
  have hsub : insert v (G.neighborFinset v ∩ G.neighborFinset u) ⊆ G.neighborFinset u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwv | hmem
    · subst hwv; exact (G.mem_neighborFinset u w).mpr huv.symm
    · exact (Finset.mem_inter.mp hmem).2
  have hv_not : v ∉ G.neighborFinset v ∩ G.neighborFinset u := by
    simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hv_not]
  omega

private lemma trunc3_eq (G : SimpleGraph V) {k : ℕ} (v : V) (c : V → Fin k) :
    truncCluster G 3 v c =
      1 + (∑ u ∈ G.neighborFinset v, if c u = c v then (1 : ℝ) else 0) +
      (∑ w ∈ distTwoSet G v, if ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v then (1 : ℝ) else 0) := by
  unfold truncCluster
  have hpart : ∀ w : V, reachLT G 3 v w c =
      (if w = v then 1 else 0) +
      (if G.Adj v w ∧ c w = c v then 1 else 0) +
      (if w ∈ distTwoSet G v ∧ ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v then 1 else 0) := by
    intro w
    by_cases hwv : w = v
    · subst hwv
      have h1 : ∃ p : G.Walk w w, p.length < 3 ∧ p.IsPath ∧ monoPath G c p :=
        ⟨.nil, by simp, SimpleGraph.Walk.IsPath.nil, fun u hu => by simp at hu; rw [hu]⟩
      simp [reachLT, h1, distTwoSet]
      have hnil : ∃ p : G.Walk w w, p.length < 3 ∧ p.Nil ∧ monoPath G c p :=
        ⟨.nil, by simp, SimpleGraph.Walk.Nil.nil, fun u hu => by simp at hu; rw [hu]⟩
      exact hnil
    · by_cases hadj : G.Adj v w
      · have hd2 : w ∉ distTwoSet G v := by simp [distTwoSet, hadj]
        by_cases hcw : c w = c v
        · have h1 : ∃ p : G.Walk v w, p.length < 3 ∧ p.IsPath ∧ monoPath G c p :=
            ⟨.cons hadj .nil, by simp, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [Ne.symm hwv]),
              fun u hu => by simp at hu; rcases hu with rfl | rfl <;> [rfl; exact hcw]⟩
          simp [reachLT, h1, hwv, hadj, hcw, hd2]
        · have h0 : ¬ ∃ p : G.Walk v w, p.length < 3 ∧ p.IsPath ∧ monoPath G c p := by
            rintro ⟨p, _, _, hmp⟩; exact hcw (hmp w p.end_mem_support)
          simp [reachLT, h0, hwv, hadj, hcw, hd2]
      · -- not equal and not adjacent: only length-2 paths can witness reachLT 3
        have hiff : (∃ p : G.Walk v w, p.length < 3 ∧ p.IsPath ∧ monoPath G c p) ↔
            (w ∈ distTwoSet G v ∧ ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v) := by
          constructor
          · rintro ⟨p, hlen, _, hmp⟩
            cases p with
            | nil => exact absurd rfl hwv
            | @cons _ u _ hvu p1 =>
              cases p1 with
              | nil => exact absurd hvu hadj
              | @cons _ u2 _ huu2 p2 =>
                cases p2 with
                | nil =>
                  have hu_mem : u ∈ commonNbrs G v w := by
                    simp [commonNbrs, SimpleGraph.mem_neighborFinset, hvu, huu2.symm]
                  have hd2 : w ∈ distTwoSet G v :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hadj, ⟨u, hu_mem⟩⟩
                  exact ⟨hd2, u, hu_mem, hmp u (by simp), hmp w (by simp)⟩
                | cons _ _ => simp at hlen; omega
          · rintro ⟨_, u, hu, hcu, hcw⟩
            simp only [commonNbrs, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
            refine ⟨.cons hu.1 (.cons hu.2.symm .nil), by simp, ?_, ?_⟩
            · rw [SimpleGraph.Walk.isPath_def]
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
              exact ⟨⟨hu.1.ne, Ne.symm hwv⟩, ⟨hu.2.ne.symm, id⟩⟩
            · intro x hx
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · rfl
              · exact hcu
              · exact hcw
        simp [reachLT, hwv, hadj, hiff]
  simp_rw [hpart, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · rw [← Finset.sum_filter, ← Finset.sum_filter (s := G.neighborFinset v)]
      congr 1; apply Finset.ext; intro w; simp [SimpleGraph.mem_neighborFinset]
  · rw [← Finset.sum_filter, ← Finset.sum_filter (s := distTwoSet G v)]
    congr 1; apply Finset.ext; intro w; simp

/-- Elementary union + Bonferroni bounds on `P(∃ u ∈ S : c u = c v ∧ c w = c v)` for `v, w ∉ S`. -/
private lemma colorExp_exists_common {k : ℕ} (hk : 0 < k) (v w : V) (hvw : w ≠ v)
    (S : Finset V) (hvS : v ∉ S) (hwS : w ∉ S) :
    (S.card : ℝ) / (k : ℝ) ^ 2 - ((S.card : ℝ) * (S.card : ℝ)) / (k : ℝ) ^ 3 ≤
      colorExp k (fun c => if ∃ u ∈ S, c u = c v ∧ c w = c v then (1 : ℝ) else 0) ∧
    colorExp k (fun c => if ∃ u ∈ S, c u = c v ∧ c w = c v then (1 : ℝ) else 0) ≤
      (S.card : ℝ) / (k : ℝ) ^ 2 := by
  have hsingle : ∀ u ∈ S,
      colorExp k (fun c => if c u = c v ∧ c w = c v then (1 : ℝ) else 0) = ((k : ℝ) ^ 2)⁻¹ := by
    intro u hu
    let T : Finset V := {v, w, u}
    have hT_ne : T.Nonempty := ⟨v, by simp [T]⟩
    have hT_card : T.card = 3 := by
      have hv1 : v ∉ ({w, u} : Finset V) := by
        simp [hvw.symm, show v ≠ u from fun h => hvS (h ▸ hu)]
      have hw1 : w ∉ ({u} : Finset V) := by
        simp [show w ≠ u from fun h => hwS (h ▸ hu)]
      simp [T, hv1, hw1]
    have heq : ∀ c : V → Fin k,
        (c u = c v ∧ c w = c v) ↔ ∀ x ∈ T, ∀ y ∈ T, c x = c y := by
      intro c
      constructor
      · rintro ⟨hcu, hcw⟩ x hx y hy
        have hx' : c x = c v := by simp [T] at hx; rcases hx with rfl | rfl | rfl <;> first | rfl | assumption
        have hy' : c y = c v := by simp [T] at hy; rcases hy with rfl | rfl | rfl <;> first | rfl | assumption
        exact hx'.trans hy'.symm
      · intro h
        exact ⟨h u (by simp [T]) v (by simp [T]), h w (by simp [T]) v (by simp [T])⟩
    simp_rw [heq]
    rw [colorExp_allEq hk T hT_ne, hT_card]
  have hpair : ∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 →
      colorExp k (fun c => if c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0) =
        ((k : ℝ) ^ 3)⁻¹ := by
    intro u1 hu1 u2 hu2 hne
    let T : Finset V := {v, w, u1, u2}
    have hT_ne : T.Nonempty := ⟨v, by simp [T]⟩
    have hT_card : T.card = 4 := by
      have h1 : v ∉ ({w, u1, u2} : Finset V) := by
        simp [hvw.symm, show v ≠ u1 from fun h => hvS (h ▸ hu1),
          show v ≠ u2 from fun h => hvS (h ▸ hu2)]
      have h2 : w ∉ ({u1, u2} : Finset V) := by
        simp [show w ≠ u1 from fun h => hwS (h ▸ hu1),
          show w ≠ u2 from fun h => hwS (h ▸ hu2)]
      have h3 : u1 ∉ ({u2} : Finset V) := by simp [hne]
      simp [T, h1, h2, h3]
    have heq : ∀ c : V → Fin k,
        (c u1 = c v ∧ c u2 = c v ∧ c w = c v) ↔ ∀ x ∈ T, ∀ y ∈ T, c x = c y := by
      intro c
      constructor
      · rintro ⟨hc1, hc2, hcw⟩ x hx y hy
        have hx' : c x = c v := by simp [T] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | rfl | assumption
        have hy' : c y = c v := by simp [T] at hy; rcases hy with rfl | rfl | rfl | rfl <;> first | rfl | assumption
        exact hx'.trans hy'.symm
      · intro h
        exact ⟨h u1 (by simp [T]) v (by simp [T]), h u2 (by simp [T]) v (by simp [T]),
          h w (by simp [T]) v (by simp [T])⟩
    simp_rw [heq]
    rw [colorExp_allEq hk T hT_ne, hT_card]
  constructor
  · have hbonf : ∀ c : V → Fin k,
        (∑ u ∈ S, if c u = c v ∧ c w = c v then (1 : ℝ) else 0) -
        (∑ u1 ∈ S, ∑ u2 ∈ S, if u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0) ≤
        if ∃ u ∈ S, c u = c v ∧ c w = c v then (1 : ℝ) else 0 := by
      intro c
      let A := S.filter fun u => c u = c v ∧ c w = c v
      have hs1 : (∑ u ∈ S, if c u = c v ∧ c w = c v then (1 : ℝ) else 0) = (A.card : ℝ) := by
        simp [A, Finset.sum_boole]
      have hs2 : (∑ u1 ∈ S, ∑ u2 ∈ S,
          if u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0) =
          (A.card : ℝ) * ((A.card : ℝ) - 1) := by
        have : ∀ u1 ∈ S, (∑ u2 ∈ S, if u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0) =
            if u1 ∈ A then ((A.card : ℝ) - 1) else 0 := by
          intro u1 hu1
          by_cases h1 : u1 ∈ A
          · rw [if_pos h1]
            have h1p := (Finset.mem_filter.mp h1).2
            have hf : (S.filter fun u2 => u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v) = A.erase u1 := by
              apply Finset.ext; intro u2
              simp only [Finset.mem_filter, Finset.mem_erase, A, h1p.1, h1p.2, true_and, and_true]
              constructor
              · rintro ⟨hmem, hne, hc2⟩; exact ⟨hne.symm, hmem, hc2⟩
              · rintro ⟨hne, hmem, hc2⟩; exact ⟨hmem, hne.symm, hc2⟩
            rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem h1]
            have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨u1, h1⟩
            push_cast [hpos]; ring
          · rw [if_neg h1]
            apply Finset.sum_eq_zero
            intro u2 _
            refine if_neg fun h => h1 (Finset.mem_filter.mpr ⟨hu1, h.2.1, h.2.2.2⟩)
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        have hf : S.filter (fun u => u ∈ A) = A := by ext u; simp [A]
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      rw [hs1, hs2]
      by_cases hne : A.Nonempty
      · have hex : ∃ u ∈ S, c u = c v ∧ c w = c v := by
          obtain ⟨u, hu⟩ := hne; exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
        rw [if_pos hex]
        have hc : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.one_le_card.mpr hne
        nlinarith only [hc]
      · have hc0 : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        have hno : ¬ ∃ u ∈ S, c u = c v ∧ c w = c v := fun ⟨u, hu, hp⟩ =>
          hne ⟨u, Finset.mem_filter.mpr ⟨hu, hp⟩⟩
        rw [if_neg hno, hc0]; norm_num
    have hE := colorExp_mono hbonf
    rw [colorExp_sub, colorExp_sum, colorExp_sum] at hE
    have hs1 : ∑ u ∈ S, colorExp k (fun c => if c u = c v ∧ c w = c v then (1 : ℝ) else 0) =
        (S.card : ℝ) / (k : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hs2 : ∑ u1 ∈ S, colorExp k (fun c => ∑ u2 ∈ S,
          if u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0) ≤
        ((S.card : ℝ) * (S.card : ℝ)) / (k : ℝ) ^ 3 := by
      calc ∑ u1 ∈ S, colorExp k (fun c => ∑ u2 ∈ S,
              if u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0)
          = ∑ u1 ∈ S, ∑ u2 ∈ S, colorExp k (fun c =>
              if u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro u1 _; exact colorExp_sum _ _
        _ ≤ ∑ _u1 ∈ S, ∑ _u2 ∈ S, ((k : ℝ) ^ 3)⁻¹ := by
            apply Finset.sum_le_sum; intro u1 hu1
            apply Finset.sum_le_sum; intro u2 hu2
            by_cases hne : u1 = u2
            · simp [hne, colorExp]
            · simp_rw [show ∀ c : V → Fin k,
                (u1 ≠ u2 ∧ c u1 = c v ∧ c u2 = c v ∧ c w = c v) ↔
                  (c u1 = c v ∧ c u2 = c v ∧ c w = c v) from fun c => by simp [hne]]
              rw [hpair u1 hu1 u2 hu2 hne]
        _ = ((S.card : ℝ) * (S.card : ℝ)) / (k : ℝ) ^ 3 := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
    linarith only [hE, hs1, hs2]
  · have hunion : ∀ c : V → Fin k,
        (if ∃ u ∈ S, c u = c v ∧ c w = c v then (1 : ℝ) else 0) ≤
        ∑ u ∈ S, if c u = c v ∧ c w = c v then (1 : ℝ) else 0 := by
      intro c
      split_ifs with h
      · obtain ⟨u, hu, hp⟩ := h
        calc (1 : ℝ) = if c u = c v ∧ c w = c v then 1 else 0 := (if_pos hp).symm
          _ ≤ ∑ x ∈ S, if c x = c v ∧ c w = c v then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun x => if c x = c v ∧ c w = c v then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hu
      · positivity
    have hE := colorExp_mono hunion
    rw [colorExp_sum] at hE
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hE
    exact hE

/-- Second-order expansion of `E[|C(v)|]` for any finite graph of max degree `Δ < k`. -/
private lemma colorExp_cells_expansion (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ u : V, (G.neighborFinset u).card ≤ Δ) {k : ℕ} (hk : Δ < k) (v : V) :
    let d1 := ((G.neighborFinset v).card : ℝ)
    let p2 := (p2Count G v : ℝ)
    1 + d1 / k + p2 / (k : ℝ) ^ 2 - (Δ : ℝ) * p2 / (k : ℝ) ^ 3 ≤
      colorExp k (fun c => (cellsInCluster (monoGraph G c) v : ℝ)) ∧
    colorExp k (fun c => (cellsInCluster (monoGraph G c) v : ℝ)) ≤
      1 + d1 / k + p2 / (k : ℝ) ^ 2 + ((Δ : ℝ) / k) ^ 3 / (1 - (Δ : ℝ) / k) := by
  have hkpos : 0 < k := by omega
  have htrunc : colorExp k (truncCluster G 3 v) =
      1 + ((G.neighborFinset v).card : ℝ) / k +
      ∑ w ∈ distTwoSet G v,
        colorExp k (fun c => if ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v then (1 : ℝ) else 0) := by
    have hf_eq : truncCluster (k := k) G 3 v = fun c =>
        1 + (∑ u ∈ G.neighborFinset v, if c u = c v then (1 : ℝ) else 0) +
        (∑ w ∈ distTwoSet G v, if ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v then (1 : ℝ) else 0) :=
      funext (trunc3_eq G v)
    rw [hf_eq]
    rw [colorExp_add, colorExp_add, colorExp_const hkpos, colorExp_sum, colorExp_sum]
    congr 1
    congr 1
    have h1 : ∀ u ∈ G.neighborFinset v,
        colorExp k (fun c => if c u = c v then (1 : ℝ) else 0) = ((k : ℝ) ^ 1)⁻¹ := by
      intro u hu
      have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
      let T : Finset V := {v, u}
      have heq : ∀ c : V → Fin k, c u = c v ↔ ∀ x ∈ T, ∀ y ∈ T, c x = c y := by
        intro c; constructor
        · intro h x hx y hy
          have hx' : c x = c v := by simp [T] at hx; rcases hx with rfl | rfl <;> [rfl; exact h]
          have hy' : c y = c v := by simp [T] at hy; rcases hy with rfl | rfl <;> [rfl; exact h]
          exact hx'.trans hy'.symm
        · intro h; exact h u (by simp [T]) v (by simp [T])
      simp_rw [heq]
      rw [colorExp_allEq hkpos T ⟨v, by simp [T]⟩]
      have hcard : T.card = 2 := Finset.card_pair huv.symm
      rw [hcard]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, pow_one, ← div_eq_mul_inv]
  have htail := colorExp_trunc_bounds G Δ hΔ hk v 3
  have hlo_d2 : (p2Count G v : ℝ) / (k : ℝ) ^ 2 - (Δ : ℝ) * (p2Count G v : ℝ) / (k : ℝ) ^ 3 ≤
      ∑ w ∈ distTwoSet G v,
        colorExp k (fun c => if ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v then (1 : ℝ) else 0) := by
    have hp2_cast : (p2Count G v : ℝ) = ∑ w ∈ distTwoSet G v, ((commonNbrs G v w).card : ℝ) := by
      simp [p2Count]
    rw [hp2_cast, Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro w hw
    have hw_p := (Finset.mem_filter.mp hw).2
    have hS_le : ((commonNbrs G v w).card : ℝ) ≤ Δ := by
      have : (commonNbrs G v w).card ≤ (G.neighborFinset v).card :=
        Finset.card_le_card Finset.inter_subset_left
      exact_mod_cast this.trans (hΔ v)
    have hlo := (colorExp_exists_common hkpos v w hw_p.1 (commonNbrs G v w)
      (by simp [commonNbrs, SimpleGraph.mem_neighborFinset])
      (by simp [commonNbrs, SimpleGraph.mem_neighborFinset])).1
    have hsq : ((commonNbrs G v w).card : ℝ) * (commonNbrs G v w).card ≤
        (Δ : ℝ) * (commonNbrs G v w).card := by
      exact mul_le_mul_of_nonneg_right hS_le (by positivity)
    have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ (k : ℝ) ^ 3 by positivity)
    linarith only [hlo, hdiv]
  have hhi_d2 : ∑ w ∈ distTwoSet G v,
        colorExp k (fun c => if ∃ u ∈ commonNbrs G v w, c u = c v ∧ c w = c v then (1 : ℝ) else 0) ≤
      (p2Count G v : ℝ) / (k : ℝ) ^ 2 := by
    have hp2_cast : (p2Count G v : ℝ) = ∑ w ∈ distTwoSet G v, ((commonNbrs G v w).card : ℝ) := by
      simp [p2Count]
    rw [hp2_cast, Finset.sum_div]
    apply Finset.sum_le_sum
    intro w hw
    have hw_p := (Finset.mem_filter.mp hw).2
    exact (colorExp_exists_common hkpos v w hw_p.1 (commonNbrs G v w)
      (by simp [commonNbrs, SimpleGraph.mem_neighborFinset])
      (by simp [commonNbrs, SimpleGraph.mem_neighborFinset])).2
  refine ⟨?_, ?_⟩ <;> linarith only [htrunc, htail.1, htail.2, hlo_d2, hhi_d2]

/-- If two vertices in two graphs have isomorphic `R`-balls (via a bijection between
their `< R`-reachable vertex sets preserving adjacency and basepoint), then their
truncated cluster-size expectations `colorExp k (truncCluster G R v)` are equal. -/
private def walkToComap {G : SimpleGraph V} (B : Finset V) :
    ∀ {a b : V} (p : G.Walk a b) (h : ∀ u ∈ p.support, u ∈ B),
      (G.comap Subtype.val).Walk ⟨a, h a p.start_mem_support⟩ ⟨b, h b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons hax rest, h =>
    .cons (show (G.comap Subtype.val).Adj ⟨a, h a List.mem_cons_self⟩
      ⟨_, h _ (List.mem_cons_of_mem a rest.start_mem_support)⟩ from hax)
      (walkToComap B rest (fun u hu => h u (List.mem_cons_of_mem a hu)))

private lemma walkToComap_length {G : SimpleGraph V} (B : Finset V)
    {a b : V} (p : G.Walk a b) (h : ∀ u ∈ p.support, u ∈ B) :
    (walkToComap B p h).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

private lemma walkToComap_support_map {G : SimpleGraph V} (B : Finset V)
    {a b : V} (p : G.Walk a b) (h : ∀ u ∈ p.support, u ∈ B) :
    (walkToComap B p h).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) (ih _)

private lemma colorExp_trunc_eq_comap (G : SimpleGraph V) (k R : ℕ) (hk : 0 < k)
    (v : V) (B : Finset V) (hB : ∀ w, (∃ p : G.Walk v w, p.length < R) → w ∈ B) (hR : 0 < R) :
    colorExp k (truncCluster G R v) =
      colorExp k (truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩) := by
  let f : (V → Fin k) → (↥B → Fin k) := fun c x => c x.1
  have hval : ∀ c : V → Fin k,
      truncCluster G R v c =
      truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩ (f c) := by
    intro c
    unfold truncCluster
    have hzero : ∀ w : V, w ∉ B → reachLT G R v w c = 0 := by
      intro w hw; unfold reachLT
      exact if_neg fun ⟨p, hlen, _, _⟩ => hw (hB w ⟨p, hlen⟩)
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun w _ hw => hzero w hw)]
    rw [← Finset.sum_coe_sort B]
    apply Finset.sum_congr rfl
    intro x _
    unfold reachLT
    congr 1; apply propext
    constructor
    · rintro ⟨p, hlen, hp, hmp⟩
      have hmem : ∀ u ∈ p.support, u ∈ B := fun u hu => by
        let ht := p.takeUntil u hu
        have hl : ht.length ≤ p.length := by
          have := congrArg SimpleGraph.Walk.length (p.take_spec hu)
          rw [SimpleGraph.Walk.length_append] at this
          exact (Nat.le_add_right ht.length _).trans this.le
        exact hB u ⟨ht, lt_of_le_of_lt hl hlen⟩
      let q : (G.comap Subtype.val).Walk ⟨v, hB v ⟨.nil, hR⟩⟩ x := walkToComap B p hmem
      refine ⟨q, (walkToComap_length B p hmem).symm ▸ hlen, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        exact List.Nodup.of_map Subtype.val ((walkToComap_support_map B p hmem).symm ▸ hp.support_nodup)
      · intro u hu
        have hmem_u : u.1 ∈ p.support :=
          (walkToComap_support_map B p hmem) ▸ List.mem_map_of_mem (f := Subtype.val) hu
        exact hmp u.1 hmem_u
    · rintro ⟨q, hlen, hq, hmq⟩
      let p : G.Walk v x.1 := q.map (⟨Subtype.val, fun h => h⟩ : G.comap Subtype.val →g G)
      refine ⟨p, by simpa [p] using hlen, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        rw [show p.support = q.support.map Subtype.val from SimpleGraph.Walk.support_map _ _]
        exact hq.support_nodup.map Subtype.val_injective
      · intro u hu
        simp only [p, SimpleGraph.Walk.support_map, List.mem_map] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        exact hmq y hy
  have hfun : (fun c => truncCluster G R v c) =
      fun c => truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩ (f c) := funext hval
  let g_eq : (V → Fin k) ≃ (↥B → Fin k) × ({x : V // x ∉ B} → Fin k) :=
    { toFun := fun c => (fun x => c x.1, fun x => c x.1)
      invFun := fun p x => if hx : x ∈ B then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
      left_inv := fun c => by funext x; by_cases hx : x ∈ B <;> simp [hx]
      right_inv := fun p => by
        apply Prod.ext
        · funext x; simp [x.2]
        · funext x; simp [x.2] }
  unfold colorExp
  rw [hfun, ← Equiv.sum_comp g_eq.symm, Fintype.sum_prod_type]
  have hf : ∀ a : ↥B → Fin k, ∀ b : {x : V // x ∉ B} → Fin k, f (g_eq.symm (a, b)) = a := by
    intro a b; funext x; change (if hx : x.1 ∈ B then a ⟨x.1, hx⟩ else b ⟨x.1, hx⟩) = a x; rw [dif_pos x.2]
  have hsum_eq : (∑ a : ↥B → Fin k, ∑ b : {x : V // x ∉ B} → Fin k,
      truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩ (f (g_eq.symm (a, b)))) =
      (∑ a : ↥B → Fin k, truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩ a) *
        (Fintype.card ({x : V // x ∉ B} → Fin k) : ℝ) := by
    calc _ = ∑ a : ↥B → Fin k, ∑ _b : {x : V // x ∉ B} → Fin k,
              truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩ a :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hf a b]
      _ = ∑ a : ↥B → Fin k, (Fintype.card ({x : V // x ∉ B} → Fin k) : ℝ) *
              truncCluster (G.comap Subtype.val) R ⟨v, hB v ⟨.nil, hR⟩⟩ a :=
            Finset.sum_congr rfl fun a _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [← Finset.mul_sum, mul_comm]
  rw [hsum_eq]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hcomp : Fintype.card {x : V // x ∉ B} = Fintype.card V - Fintype.card ↥B :=
    Fintype.card_subtype_compl _
  rw [hcomp]
  have hle : Fintype.card ↥B ≤ Fintype.card V := by
    rw [Fintype.card_coe]; exact Finset.card_le_univ _
  have hexp : Fintype.card V = Fintype.card ↥B + (Fintype.card V - Fintype.card ↥B) := by omega
  have hkr : (k : ℝ) ≠ 0 := by positivity
  push_cast
  rw [hexp, pow_add]
  field_simp [hkr]
  rw [Nat.add_sub_cancel_left, mul_comm]
  congr 1; apply congrArg (fun inst => @Finset.sum _ _ _ (@Finset.univ _ inst) _); exact Subsingleton.elim _ _

private lemma colorExp_trunc_eq_of_ball_iso {V1 V2 : Type} [Fintype V1] [Fintype V2]
    (G1 : SimpleGraph V1) (G2 : SimpleGraph V2) (k R : ℕ) (v1 : V1) (v2 : V2)
    (B1 : Finset V1) (B2 : Finset V2)
    (hB1 : ∀ w, (∃ p : G1.Walk v1 w, p.length < R) → w ∈ B1)
    (hB2 : ∀ w, (∃ p : G2.Walk v2 w, p.length < R) → w ∈ B2)
    (e : ↥B1 ≃ ↥B2)
    (hR : 0 < R)
    (he0 : e ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩ = ⟨v2, hB2 v2 ⟨.nil, hR⟩⟩)
    (hadj : ∀ x y : ↥B1, G1.Adj x.1 y.1 ↔ G2.Adj (e x).1 (e y).1) :
    colorExp k (truncCluster G1 R v1) = colorExp k (truncCluster G2 R v2) := by
  have hk_ne : k = 0 ∨ 0 < k := Nat.eq_zero_or_pos k
  rcases hk_ne with rfl | hk
  · haveI : IsEmpty (V1 → Fin 0) := ⟨fun f => Fin.elim0 (f v1)⟩
    haveI : IsEmpty (V2 → Fin 0) := ⟨fun f => Fin.elim0 (f v2)⟩
    unfold colorExp
    simp [Fintype.sum_empty]
  rw [colorExp_trunc_eq_comap G1 k R hk v1 B1 hB1 hR,
      colorExp_trunc_eq_comap G2 k R hk v2 B2 hB2 hR]
  let iso : G1.comap Subtype.val ≃g G2.comap Subtype.val :=
    { toEquiv := e, map_rel_iff' := fun {x y} => (hadj x y).symm }
  unfold colorExp
  rw [Fintype.card_congr e]
  congr 1
  let cEquiv : (↥B2 → Fin k) ≃ (↥B1 → Fin k) := Equiv.arrowCongr e.symm (Equiv.refl _)
  trans ∑ c : ↥B2 → Fin k, truncCluster (G1.comap Subtype.val) R ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩ (cEquiv c)
  · convert (Equiv.sum_comp cEquiv (fun c => truncCluster (G1.comap Subtype.val) R ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩ c)).symm
  convert Finset.sum_congr rfl ?_
  intro c _
  unfold truncCluster
  trans ∑ x : ↥B1, reachLT (G2.comap Subtype.val) R ⟨v2, hB2 v2 ⟨.nil, hR⟩⟩ (e x) c
  swap
  · convert Equiv.sum_comp e (fun x => reachLT (G2.comap Subtype.val) R ⟨v2, hB2 v2 ⟨.nil, hR⟩⟩ x c)
  apply Finset.sum_congr rfl
  intro x _
  unfold reachLT
  congr 1; apply propext
  constructor
  · rintro ⟨p, hlen, hp, hmp⟩
    let q : (G2.comap Subtype.val).Walk ⟨v2, hB2 v2 ⟨.nil, hR⟩⟩ (e x) :=
      (p.map iso.toHom).copy he0 rfl
    refine ⟨q, by simpa [q] using hlen, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      simpa [q] using hp.support_nodup.map iso.injective
    · intro u hu
      simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      have h0u : cEquiv c ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩ = c ⟨v2, hB2 v2 ⟨.nil, hR⟩⟩ := by
        show c (e ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩) = _; rw [he0]
      exact (hmp y hy).trans h0u
  · rintro ⟨q, hlen, hq, hmq⟩
    let p : (G1.comap Subtype.val).Walk ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩ x :=
      (q.map iso.symm.toHom).copy (iso.symm_apply_eq.mpr he0.symm) (by change e.symm (e x) = x; simp)
    refine ⟨p, by simpa [p] using hlen, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      simpa [p] using hq.support_nodup.map iso.symm.injective
    · intro u hu
      simp only [p, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      have hy1 : cEquiv c (iso.symm y) = c y := by
        show c (e (e.symm y)) = c y; simp
      have h0u : cEquiv c ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩ = c ⟨v2, hB2 v2 ⟨.nil, hR⟩⟩ := by
        show c (e ⟨v1, hB1 v1 ⟨.nil, hR⟩⟩) = _; rw [he0]
      exact hy1.trans ((hmq y hy).trans h0u.symm)

end GraphBounds

/-! ## Section 2: Reusable axis-aligned rectangle & right-triangle `Tile` constructors -/

section Geometry

private lemma windowBox_convex : Convex ℝ (windowBox 1) := by
  simp only [windowBox, Nat.cast_one]
  exact convex_Icc _ _

private lemma windowBox_interior_nonempty : (interior (windowBox 1)).Nonempty := by
  simp only [windowBox, Nat.cast_one]
  refine ⟨(0, 0), mem_interior_iff_mem_nhds.mpr ?_⟩
  have hmem : (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    prod_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  refine Filter.mem_of_superset hmem fun p ⟨hx, hy⟩ => ?_
  exact ⟨⟨le_of_lt hx.1, le_of_lt hy.1⟩, ⟨le_of_lt hx.2, le_of_lt hy.2⟩⟩

private lemma windowBox_bounded : Bornology.IsBounded (windowBox 1) := by
  simp only [windowBox, Nat.cast_one]
  refine Metric.isBounded_iff_subset_ball (0, 0) |>.mpr ⟨2, fun p hp => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  have hx : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.2.1]⟩
  have hy : |p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.2.2]⟩
  simp only [Real.dist_eq, sub_zero]
  exact max_lt (by linarith) (by linarith)

private lemma closedDisk_of_convex {s : Set Plane} (hc : Convex ℝ s)
    (hi : (interior s).Nonempty) (hcl : IsClosed s) (hb : Bornology.IsBounded s) :
    Nonempty (↥s ≃ₜ ↥(windowBox 1)) := by
  obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_eq (s := s) (t := windowBox 1)
    hc hi ((NormedSpace.isVonNBounded_iff ℝ).mpr hb)
    windowBox_convex windowBox_interior_nonempty ((NormedSpace.isVonNBounded_iff ℝ).mpr windowBox_bounded)
  have himg : e '' s = windowBox 1 := by
    have hclw : IsClosed (windowBox 1) := isClosed_Icc
    rwa [hcl.closure_eq, hclw.closure_eq] at h2
  have hf : ∀ x : ↥s, e x.1 ∈ windowBox 1 := fun x => by rw [← himg]; exact mem_image_of_mem e x.2
  have hg : ∀ y : ↥(windowBox 1), e.symm y.1 ∈ s := fun y => by
    have hy : y.1 ∈ e '' s := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe]; simpa using hx
  exact ⟨{ toFun := fun x => ⟨e x.1, hf x⟩
           invFun := fun y => ⟨e.symm y.1, hg y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp)
           continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) hf
           continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) hg }⟩

private lemma finRotate_four : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide
private lemma finRotate_three : ∀ i : Fin 3, finRotate 3 i = i + 1 := by decide

private lemma affineSegment_eq_segment (a b : Plane) :
    affineSegment ℝ a b = segment ℝ a b := by
  rw [affineSegment, segment_eq_image']
  ext x; simp [AffineMap.lineMap_apply_module', add_comm, smul_add]

/-- Axis-aligned closed rectangle `[x0, x1] × [y0, y1]`. -/
def rectSet (x0 x1 y0 y1 : ℝ) : Set Plane := Icc x0 x1 ×ˢ Icc y0 y1

private lemma rectSet_eq_Icc (x0 x1 y0 y1 : ℝ) :
    rectSet x0 x1 y0 y1 = Icc (x0, y0) (x1, y1) := by
  ext ⟨x, y⟩; simp [rectSet, Prod.le_def]

private lemma rectSet_interior (x0 x1 y0 y1 : ℝ) :
    interior (rectSet x0 x1 y0 y1) = Ioo x0 x1 ×ˢ Ioo y0 y1 := by
  rw [rectSet, interior_prod_eq, interior_Icc, interior_Icc]

private lemma mem_segment_iff {a b p : Plane} :
    p ∈ segment ℝ a b ↔ ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ t + s = 1 ∧ t • a + s • b = p := Iff.rfl

private lemma rectSet_frontier (x0 x1 y0 y1 : ℝ) :
    frontier (rectSet x0 x1 y0 y1) = rectSet x0 x1 y0 y1 \ (Ioo x0 x1 ×ˢ Ioo y0 y1) := by
  rw [frontier, rectSet_interior]
  unfold rectSet
  rw [(isClosed_Icc.prod isClosed_Icc).closure_eq]

private lemma not_collinear_triple_rect {a b c : Plane}
    (h : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) := by
  intro hc
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨t1, ht1⟩ := hv b (by simp)
  obtain ⟨t2, ht2⟩ := hv c (by simp)
  have hb1 : b.1 - a.1 = t1 * v.1 := by have := congrArg Prod.fst ht1; simp at this; linarith
  have hb2 : b.2 - a.2 = t1 * v.2 := by have := congrArg Prod.snd ht1; simp at this; linarith
  have hc1 : c.1 - a.1 = t2 * v.1 := by have := congrArg Prod.fst ht2; simp at this; linarith
  have hc2 : c.2 - a.2 = t2 * v.2 := by have := congrArg Prod.snd ht2; simp at this; linarith
  apply h; rw [hb1, hb2, hc1, hc2]; ring

private lemma seg_horiz_mem {x0 x1 y : ℝ} (h : x0 ≤ x1) {p : Plane} :
    p ∈ segment ℝ (x0, y) (x1, y) ↔ p.1 ∈ Icc x0 x1 ∧ p.2 = y := by
  rw [mem_segment_iff]
  constructor
  · rintro ⟨t, s, ht, hs, hts, rfl⟩
    have hx1 : (t • (x0, y) + s • (x1, y)).1 = t * x0 + s * x1 := rfl
    have hy1 : (t • (x0, y) + s • (x1, y)).2 = t * y + s * y := rfl
    rw [hx1, hy1]
    have hlo : x0 ≤ t * x0 + s * x1 := by
      have := mul_le_mul_of_nonneg_left h hs
      have hts' : t * x0 + s * x0 = x0 := by rw [← add_mul, hts, one_mul]
      linarith
    have hhi : t * x0 + s * x1 ≤ x1 := by
      have := mul_le_mul_of_nonneg_left h ht
      have hts' : t * x1 + s * x1 = x1 := by rw [← add_mul, hts, one_mul]
      linarith
    have hy' : t * y + s * y = y := by rw [← add_mul, hts, one_mul]
    exact ⟨⟨hlo, hhi⟩, hy'⟩
  · rintro ⟨⟨h1, h2⟩, hy⟩
    by_cases heq : x0 = x1
    · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> simp [hy] <;> linarith
    · have hlt : x0 < x1 := lt_of_le_of_ne h heq
      let s := (p.1 - x0) / (x1 - x0)
      refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
      · show 0 ≤ 1 - (p.1 - x0) / (x1 - x0)
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · exact div_nonneg (by linarith) (by linarith)
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, s]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hy]; ring

private lemma seg_vert_mem {x y0 y1 : ℝ} (h : y0 ≤ y1) {p : Plane} :
    p ∈ segment ℝ (x, y0) (x, y1) ↔ p.1 = x ∧ p.2 ∈ Icc y0 y1 := by
  rw [mem_segment_iff]
  constructor
  · rintro ⟨t, s, ht, hs, hts, rfl⟩
    have hx1 : (t • (x, y0) + s • (x, y1)).1 = t * x + s * x := rfl
    have hy1 : (t • (x, y0) + s • (x, y1)).2 = t * y0 + s * y1 := rfl
    rw [hx1, hy1]
    have hlo : y0 ≤ t * y0 + s * y1 := by
      have := mul_le_mul_of_nonneg_left h hs
      have hts' : t * y0 + s * y0 = y0 := by rw [← add_mul, hts, one_mul]
      linarith
    have hhi : t * y0 + s * y1 ≤ y1 := by
      have := mul_le_mul_of_nonneg_left h ht
      have hts' : t * y1 + s * y1 = y1 := by rw [← add_mul, hts, one_mul]
      linarith
    have hx' : t * x + s * x = x := by rw [← add_mul, hts, one_mul]
    exact ⟨hx', ⟨hlo, hhi⟩⟩
  · rintro ⟨hx, ⟨h1, h2⟩⟩
    by_cases heq : y0 = y1
    · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> simp [hx] <;> linarith
    · have hlt : y0 < y1 := lt_of_le_of_ne h heq
      let s := (p.2 - y0) / (y1 - y0)
      refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
      · show 0 ≤ 1 - (p.2 - y0) / (y1 - y0)
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · exact div_nonneg (by linarith) (by linarith)
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hx]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring

private def rectV (x0 x1 y0 y1 : ℝ) : Fin 4 → Plane :=
  ![(x0, y0), (x1, y0), (x1, y1), (x0, y1)]

noncomputable def rectTile (x0 x1 y0 y1 : ℝ) (hx : x0 < x1) (hy : y0 < y1) : Tile where
  sideCount := 4
  atLeastThree := by norm_num
  polygon := ⟨rectV x0 x1 y0 y1⟩
  distinctCorners := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [rectV] at h ⊢ <;> linarith
  genuineCorners := by
    intro i
    fin_cases i
    · refine not_collinear_triple_rect ?_
      change ((x1 - x0) * (y1 - y0) - (y0 - y0) * (x1 - x0)) ≠ 0
      have : (x1 - x0) * (y1 - y0) - (y0 - y0) * (x1 - x0) = (x1 - x0) * (y1 - y0) := by ring
      rw [this]; exact ne_of_gt (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
    · refine not_collinear_triple_rect ?_
      change ((x1 - x1) * (y1 - y0) - (y1 - y0) * (x0 - x1)) ≠ 0
      have : (x1 - x1) * (y1 - y0) - (y1 - y0) * (x0 - x1) = (x1 - x0) * (y1 - y0) := by ring
      rw [this]; exact ne_of_gt (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
    · refine not_collinear_triple_rect ?_
      change ((x0 - x1) * (y0 - y1) - (y1 - y1) * (x0 - x1)) ≠ 0
      have : (x0 - x1) * (y0 - y1) - (y1 - y1) * (x0 - x1) = (x1 - x0) * (y1 - y0) := by ring
      rw [this]; exact ne_of_gt (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
    · refine not_collinear_triple_rect ?_
      change ((x0 - x0) * (y0 - y1) - (y0 - y1) * (x1 - x0)) ≠ 0
      have : (x0 - x0) * (y0 - y1) - (y0 - y1) * (x1 - x0) = (x1 - x0) * (y1 - y0) := by ring
      rw [this]; exact ne_of_gt (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
  region := rectSet x0 x1 y0 y1
  closedDisk := by
    refine closedDisk_of_convex ?_ ?_ (isClosed_Icc.prod isClosed_Icc) ?_
    · rw [rectSet_eq_Icc]; exact convex_Icc _ _
    · rw [rectSet_interior]
      exact ⟨((x0 + x1) / 2, (y0 + y1) / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · refine Metric.isBounded_iff_subset_ball (0, 0) |>.mpr
        ⟨max (max |x0| |x1|) (max |y0| |y1|) + 1, fun p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ => ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      have ax : |p.1| ≤ max |x0| |x1| := abs_le.mpr
        ⟨by linarith [neg_abs_le x0, le_max_left |x0| |x1|], by linarith [le_abs_self x1, le_max_right |x0| |x1|]⟩
      have ay : |p.2| ≤ max |y0| |y1| := abs_le.mpr
        ⟨by linarith [neg_abs_le y0, le_max_left |y0| |y1|], by linarith [le_abs_self y1, le_max_right |y0| |y1|]⟩
      exact max_lt (by linarith [le_max_left (max |x0| |x1|) (max |y0| |y1|)])
        (by linarith [le_max_right (max |x0| |x1|) (max |y0| |y1|)])
  regularRegion := by
    rw [rectSet_interior, closure_prod_eq, closure_Ioo (ne_of_lt hx), closure_Ioo (ne_of_lt hy)]
    rfl
  boundaryEq := by
    rw [rectSet_frontier]
    ext p
    simp only [Set.mem_sdiff, rectSet, mem_prod, Set.mem_Icc, Set.mem_Ioo, mem_iUnion,
      Polygon.boundary, Polygon.edgeSet, finRotate_four, affineSegment_eq_segment]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩
      by_cases h1 : p.2 = y0
      · exact ⟨0, (seg_horiz_mem (le_of_lt hx)).mpr ⟨⟨hx1, hx2⟩, h1⟩⟩
      · by_cases h2 : p.1 = x1
        · exact ⟨1, (seg_vert_mem (le_of_lt hy)).mpr ⟨h2, ⟨hy1, hy2⟩⟩⟩
        · by_cases h3 : p.2 = y1
          · refine ⟨2, ?_⟩
            rw [segment_symm]
            exact (seg_horiz_mem (le_of_lt hx)).mpr ⟨⟨hx1, hx2⟩, h3⟩
          · have h4 : p.1 = x0 := by
              by_contra h4'
              exact hnot ⟨⟨lt_of_le_of_ne hx1 (Ne.symm h4'), lt_of_le_of_ne hx2 h2⟩,
                ⟨lt_of_le_of_ne hy1 (Ne.symm h1), lt_of_le_of_ne hy2 h3⟩⟩
            refine ⟨3, ?_⟩
            rw [segment_symm]
            exact (seg_vert_mem (le_of_lt hy)).mpr ⟨h4, ⟨hy1, hy2⟩⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · simp only [rectV] at hi
        obtain ⟨⟨hx1, hx2⟩, h1⟩ := (seg_horiz_mem (le_of_lt hx)).mp hi
        exact ⟨⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩, fun h => by linarith [h.2.1]⟩
      · simp only [rectV] at hi
        obtain ⟨h1, ⟨hy1, hy2⟩⟩ := (seg_vert_mem (le_of_lt hy)).mp hi
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩, fun h => by linarith [h.1.2]⟩
      · simp only [rectV] at hi; rw [segment_symm] at hi
        obtain ⟨⟨hx1, hx2⟩, h1⟩ := (seg_horiz_mem (le_of_lt hx)).mp hi
        exact ⟨⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩, fun h => by linarith [h.2.2]⟩
      · simp only [rectV] at hi; rw [segment_symm] at hi
        obtain ⟨h1, ⟨hy1, hy2⟩⟩ := (seg_vert_mem (le_of_lt hy)).mp hi
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩, fun h => by linarith [h.1.1]⟩

/-- Lower right triangle inside `[i, i+1] × [j, j+1]`: `y - j ≤ x - i`. -/
def triLSet (i j : ℤ) : Set Plane :=
  {p | (i : ℝ) ≤ p.1 ∧ p.1 ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ p.2 ∧ p.2 - (j : ℝ) ≤ p.1 - (i : ℝ)}

/-- Upper right triangle inside `[i, i+1] × [j, j+1]`: `x - i ≤ y - j`. -/
def triUSet (i j : ℤ) : Set Plane :=
  {p | (i : ℝ) ≤ p.1 ∧ p.1 ≤ (i : ℝ) + 1 ∧ p.2 ≤ (j : ℝ) + 1 ∧ p.1 - (i : ℝ) ≤ p.2 - (j : ℝ)}

private def triLOpen (i j : ℤ) : Set Plane :=
  {p | (i : ℝ) < p.1 ∧ p.1 < (i : ℝ) + 1 ∧ (j : ℝ) < p.2 ∧ p.2 - (j : ℝ) < p.1 - (i : ℝ)}

private def triUOpen (i j : ℤ) : Set Plane :=
  {p | (i : ℝ) < p.1 ∧ p.1 < (i : ℝ) + 1 ∧ p.2 < (j : ℝ) + 1 ∧ p.1 - (i : ℝ) < p.2 - (j : ℝ)}

private lemma seg_diag_mem (i j : ℤ) {p : Plane} :
    p ∈ segment ℝ ((i : ℝ), (j : ℝ)) ((i : ℝ) + 1, (j : ℝ) + 1) ↔
      (i : ℝ) ≤ p.1 ∧ p.1 ≤ (i : ℝ) + 1 ∧ p.2 - (j : ℝ) = p.1 - (i : ℝ) := by
  rw [mem_segment_iff]
  constructor
  · rintro ⟨t, s, ht, hs, hts, rfl⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hlo : (i : ℝ) ≤ t * (i : ℝ) + s * ((i : ℝ) + 1) := by
      have : t * (i : ℝ) + s * (i : ℝ) = (i : ℝ) := by rw [← add_mul, hts, one_mul]
      linarith
    have hhi : t * (i : ℝ) + s * ((i : ℝ) + 1) ≤ (i : ℝ) + 1 := by
      have : t * ((i : ℝ) + 1) + s * ((i : ℝ) + 1) = (i : ℝ) + 1 := by rw [← add_mul, hts, one_mul]
      linarith
    have heq : t * (j : ℝ) + s * ((j : ℝ) + 1) - (j : ℝ) =
        t * (i : ℝ) + s * ((i : ℝ) + 1) - (i : ℝ) := by
      have h1 : t * (i : ℝ) + s * (i : ℝ) = (i : ℝ) := by rw [← add_mul, hts, one_mul]
      have h2 : t * (j : ℝ) + s * (j : ℝ) = (j : ℝ) := by rw [← add_mul, hts, one_mul]
      linarith
    exact ⟨hlo, hhi, heq⟩
  · rintro ⟨h1, h2, he⟩
    let s := p.1 - (i : ℝ)
    refine ⟨1 - s, s, by dsimp [s]; linarith, by dsimp [s]; linarith, by ring, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, s] <;> linarith

private lemma triLSet_closed (i j : ℤ) : IsClosed (triLSet i j) := by
  unfold triLSet
  refine ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_snd.sub continuous_const) (continuous_fst.sub continuous_const)))))

private lemma triUSet_closed (i j : ℤ) : IsClosed (triUSet i j) := by
  unfold triUSet
  refine ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (continuous_fst.sub continuous_const) (continuous_snd.sub continuous_const)))))

private lemma triLSet_convex (i j : ℤ) : Convex ℝ (triLSet i j) := by
  intro p hp q hq a b ha hb hab
  simp only [triLSet, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  exact ⟨by have h1 := mul_le_mul_of_nonneg_left hp.1 ha; have h2 := mul_le_mul_of_nonneg_left hq.1 hb; linarith [mul_add a b (i : ℝ) |>.symm, show a * (i : ℝ) + b * (i : ℝ) = (i : ℝ) by rw [← add_mul, hab, one_mul]],
    by have h1 := mul_le_mul_of_nonneg_left hp.2.1 ha; have h2 := mul_le_mul_of_nonneg_left hq.2.1 hb; linarith [show a * ((i : ℝ) + 1) + b * ((i : ℝ) + 1) = (i : ℝ) + 1 by rw [← add_mul, hab, one_mul]],
    by have h1 := mul_le_mul_of_nonneg_left hp.2.2.1 ha; have h2 := mul_le_mul_of_nonneg_left hq.2.2.1 hb; linarith [show a * (j : ℝ) + b * (j : ℝ) = (j : ℝ) by rw [← add_mul, hab, one_mul]],
    by have h1 := mul_le_mul_of_nonneg_left hp.2.2.2 ha; have h2 := mul_le_mul_of_nonneg_left hq.2.2.2 hb; linarith [show a * (j : ℝ) + b * (j : ℝ) = (j : ℝ) by rw [← add_mul, hab, one_mul], show a * (i : ℝ) + b * (i : ℝ) = (i : ℝ) by rw [← add_mul, hab, one_mul]]⟩

private lemma triUSet_convex (i j : ℤ) : Convex ℝ (triUSet i j) := by
  intro p hp q hq a b ha hb hab
  simp only [triUSet, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  exact ⟨by have h1 := mul_le_mul_of_nonneg_left hp.1 ha; have h2 := mul_le_mul_of_nonneg_left hq.1 hb; linarith [show a * (i : ℝ) + b * (i : ℝ) = (i : ℝ) by rw [← add_mul, hab, one_mul]],
    by have h1 := mul_le_mul_of_nonneg_left hp.2.1 ha; have h2 := mul_le_mul_of_nonneg_left hq.2.1 hb; linarith [show a * ((i : ℝ) + 1) + b * ((i : ℝ) + 1) = (i : ℝ) + 1 by rw [← add_mul, hab, one_mul]],
    by have h1 := mul_le_mul_of_nonneg_left hp.2.2.1 ha; have h2 := mul_le_mul_of_nonneg_left hq.2.2.1 hb; linarith [show a * ((j : ℝ) + 1) + b * ((j : ℝ) + 1) = (j : ℝ) + 1 by rw [← add_mul, hab, one_mul]],
    by have h1 := mul_le_mul_of_nonneg_left hp.2.2.2 ha; have h2 := mul_le_mul_of_nonneg_left hq.2.2.2 hb; linarith [show a * (j : ℝ) + b * (j : ℝ) = (j : ℝ) by rw [← add_mul, hab, one_mul], show a * (i : ℝ) + b * (i : ℝ) = (i : ℝ) by rw [← add_mul, hab, one_mul]]⟩

private lemma triLOpen_isOpen (i j : ℤ) : IsOpen (triLOpen i j) := by
  unfold triLOpen
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_snd.sub continuous_const) (continuous_fst.sub continuous_const))))

private lemma triUOpen_isOpen (i j : ℤ) : IsOpen (triUOpen i j) := by
  unfold triUOpen
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt (continuous_fst.sub continuous_const) (continuous_snd.sub continuous_const))))

private lemma triLSet_interior (i j : ℤ) : interior (triLSet i j) = triLOpen i j := by
  apply Set.Subset.antisymm
  · intro p hp
    have hmem := mem_interior_iff_mem_nhds.mp hp
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨ε, hε, hsub⟩ := hmem
    have h := fun (dx dy : ℝ) (hdx : |dx| < ε) (hdy : |dy| < ε) =>
      hsub (show (p.1 + dx, p.2 + dy) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq, add_sub_cancel_left]
        exact max_lt hdx hdy)
    have h1 := (h (-ε / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith) (by simp; linarith)).1
    have h2 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.1
    have h3 := (h 0 (-ε / 2) (by simp; linarith) (by rw [abs_of_neg (by linarith)]; linarith)).2.2.1
    have h4 := (h 0 (ε / 2) (by simp; linarith) (by rw [abs_of_pos (by linarith)]; linarith)).2.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact interior_maximal (fun p ⟨h1, h2, h3, h4⟩ =>
      ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩) (triLOpen_isOpen i j)

private lemma triUSet_interior (i j : ℤ) : interior (triUSet i j) = triUOpen i j := by
  apply Set.Subset.antisymm
  · intro p hp
    have hmem := mem_interior_iff_mem_nhds.mp hp
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨ε, hε, hsub⟩ := hmem
    have h := fun (dx dy : ℝ) (hdx : |dx| < ε) (hdy : |dy| < ε) =>
      hsub (show (p.1 + dx, p.2 + dy) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq, add_sub_cancel_left]
        exact max_lt hdx hdy)
    have h1 := (h (-ε / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith) (by simp; linarith)).1
    have h2 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.1
    have h3 := (h 0 (ε / 2) (by simp; linarith) (by rw [abs_of_pos (by linarith)]; linarith)).2.2.1
    have h4 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact interior_maximal (fun p ⟨h1, h2, h3, h4⟩ =>
      ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩) (triUOpen_isOpen i j)

private def triLV (i j : ℤ) : Fin 3 → Plane :=
  ![((i : ℝ), (j : ℝ)), ((i : ℝ) + 1, (j : ℝ)), ((i : ℝ) + 1, (j : ℝ) + 1)]

private def triUV (i j : ℤ) : Fin 3 → Plane :=
  ![((i : ℝ), (j : ℝ)), ((i : ℝ) + 1, (j : ℝ) + 1), ((i : ℝ), (j : ℝ) + 1)]

noncomputable def triLTile (i j : ℤ) : Tile where
  sideCount := 3
  atLeastThree := le_rfl
  polygon := ⟨triLV i j⟩
  distinctCorners := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [triLV] at h ⊢ <;> linarith
  genuineCorners := by
    intro a; fin_cases a <;> refine not_collinear_triple_rect ?_ <;>
      simp [triLV, finRotate_three]
  region := triLSet i j
  closedDisk := closedDisk_of_convex (triLSet_convex i j)
    ⟨((i : ℝ) + 2/3, (j : ℝ) + 1/3), by rw [triLSet_interior]; simp [triLOpen]; norm_num⟩
    (triLSet_closed i j)
    (by
      refine Metric.isBounded_iff_subset_ball ((i : ℝ), (j : ℝ)) |>.mpr ⟨2, fun p hp => ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq]
      exact max_lt (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩)
        (abs_lt.mpr ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2, hp.2.1]⟩))
  regularRegion := by
    rw [(triLSet_convex i j).closure_interior_eq_closure_of_nonempty_interior
      ⟨((i : ℝ) + 2/3, (j : ℝ) + 1/3), by rw [triLSet_interior]; simp [triLOpen]; norm_num⟩,
      (triLSet_closed i j).closure_eq]
  boundaryEq := by
    rw [frontier, (triLSet_closed i j).closure_eq, triLSet_interior]
    ext p
    simp only [Set.mem_sdiff, triLSet, triLOpen, mem_ofPred_eq, mem_iUnion,
      Polygon.boundary, Polygon.edgeSet, finRotate_three, affineSegment_eq_segment]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      by_cases e1 : p.2 = (j : ℝ)
      · exact ⟨0, (seg_horiz_mem (by linarith)).mpr ⟨⟨h1, h2⟩, e1⟩⟩
      · by_cases e2 : p.1 = (i : ℝ) + 1
        · exact ⟨1, (seg_vert_mem (by linarith)).mpr ⟨e2, ⟨h3, by linarith⟩⟩⟩
        · have e3 : p.2 - (j : ℝ) = p.1 - (i : ℝ) := by
            by_contra e3'
            exact hnot ⟨lt_of_le_of_ne h1 fun e => e1 (by linarith), lt_of_le_of_ne h2 e2,
              lt_of_le_of_ne h3 (Ne.symm e1), lt_of_le_of_ne h4 e3'⟩
          refine ⟨2, ?_⟩
          rw [segment_symm]
          exact (seg_diag_mem i j).mpr ⟨h1, h2, e3⟩
    · rintro ⟨a, ha⟩
      fin_cases a
      · simp only [triLV] at ha
        obtain ⟨⟨h1, h2⟩, e1⟩ := (seg_horiz_mem (by linarith)).mp ha
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
      · simp only [triLV] at ha
        obtain ⟨e2, ⟨h1, h2⟩⟩ := (seg_vert_mem (by linarith)).mp ha
        exact ⟨⟨by linarith, by linarith, h1, by linarith⟩, fun h => by linarith [h.2.1]⟩
      · simp only [triLV] at ha; rw [segment_symm] at ha
        obtain ⟨h1, h2, e3⟩ := (seg_diag_mem i j).mp ha
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.2]⟩

noncomputable def triUTile (i j : ℤ) : Tile where
  sideCount := 3
  atLeastThree := le_rfl
  polygon := ⟨triUV i j⟩
  distinctCorners := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [triUV] at h ⊢ <;> linarith
  genuineCorners := by
    intro a; fin_cases a <;> refine not_collinear_triple_rect ?_ <;>
      simp [triUV, finRotate_three]
  region := triUSet i j
  closedDisk := closedDisk_of_convex (triUSet_convex i j)
    ⟨((i : ℝ) + 1/3, (j : ℝ) + 2/3), by rw [triUSet_interior]; simp [triUOpen]; norm_num⟩
    (triUSet_closed i j)
    (by
      refine Metric.isBounded_iff_subset_ball ((i : ℝ), (j : ℝ)) |>.mpr ⟨2, fun p hp => ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq]
      exact max_lt (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩)
        (abs_lt.mpr ⟨by linarith [hp.1, hp.2.2.2], by linarith [hp.2.2.1]⟩))
  regularRegion := by
    rw [(triUSet_convex i j).closure_interior_eq_closure_of_nonempty_interior
      ⟨((i : ℝ) + 1/3, (j : ℝ) + 2/3), by rw [triUSet_interior]; simp [triUOpen]; norm_num⟩,
      (triUSet_closed i j).closure_eq]
  boundaryEq := by
    rw [frontier, (triUSet_closed i j).closure_eq, triUSet_interior]
    ext p
    simp only [Set.mem_sdiff, triUSet, triUOpen, mem_ofPred_eq, mem_iUnion,
      Polygon.boundary, Polygon.edgeSet, finRotate_three, affineSegment_eq_segment]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      by_cases e1 : p.1 - (i : ℝ) = p.2 - (j : ℝ)
      · exact ⟨0, (seg_diag_mem i j).mpr ⟨h1, h2, e1.symm⟩⟩
      · by_cases e2 : p.2 = (j : ℝ) + 1
        · refine ⟨1, ?_⟩; rw [segment_symm]
          exact (seg_horiz_mem (by linarith)).mpr ⟨⟨h1, h2⟩, e2⟩
        · have e3 : p.1 = (i : ℝ) := by
            by_contra e3'
            exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm e3'), lt_of_le_of_ne h2 fun e => e2 (by linarith),
              lt_of_le_of_ne h3 e2, lt_of_le_of_ne h4 e1⟩
          refine ⟨2, ?_⟩; rw [segment_symm]
          exact (seg_vert_mem (by linarith)).mpr ⟨e3, ⟨by linarith, h3⟩⟩
    · rintro ⟨a, ha⟩
      fin_cases a
      · simp only [triUV] at ha
        obtain ⟨h1, h2, e1⟩ := (seg_diag_mem i j).mp ha
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.2]⟩
      · simp only [triUV] at ha; rw [segment_symm] at ha
        obtain ⟨⟨h1, h2⟩, e2⟩ := (seg_horiz_mem (by linarith)).mp ha
        exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
      · simp only [triUV] at ha; rw [segment_symm] at ha
        obtain ⟨e3, ⟨h1, h2⟩⟩ := (seg_vert_mem (by linarith)).mp ha
        exact ⟨⟨by linarith, by linarith, h2, by linarith⟩, fun h => by linarith [h.1]⟩

end Geometry

/-! ## Section 3: Tiling `T` (unit square grid, `cornerMean = 4`, `c₁ = 4`, `c₂ = 12`) -/

section SquareGrid

noncomputable def sqTiling : PlaneTiling where
  Cell := ℤ × ℤ
  tile p := rectTile p.1 (p.1 + 1) p.2 (p.2 + 1) (by linarith) (by linarith)
  disjointInteriors := by
    intro ⟨i1, j1⟩ ⟨i2, j2⟩ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [rectTile, rectSet_interior, mem_prod, Set.mem_Ioo] at h1 h2
    have hi : i1 = i2 := by
      have ha : (i1 : ℝ) < (i2 : ℝ) + 1 := by linarith [h1.1.1, h2.1.2]
      have hb : (i2 : ℝ) < (i1 : ℝ) + 1 := by linarith [h2.1.1, h1.1.2]
      have : i1 < i2 + 1 := by exact_mod_cast ha
      have : i2 < i1 + 1 := by exact_mod_cast hb
      omega
    have hj : j1 = j2 := by
      have ha : (j1 : ℝ) < (j2 : ℝ) + 1 := by linarith [h1.2.1, h2.2.2]
      have hb : (j2 : ℝ) < (j1 : ℝ) + 1 := by linarith [h2.2.1, h1.2.2]
      have : j1 < j2 + 1 := by exact_mod_cast ha
      have : j2 < j1 + 1 := by exact_mod_cast hb
      omega
    exact hne (Prod.ext hi hj)
  covers := by
    ext ⟨x, y⟩; simp only [mem_iUnion, mem_univ, iff_true, rectTile, rectSet, mem_prod, Set.mem_Icc]
    exact ⟨(⌊x⌋, ⌊y⌋), ⟨Int.floor_le x, le_of_lt (Int.lt_floor_add_one x)⟩,
      ⟨Int.floor_le y, le_of_lt (Int.lt_floor_add_one y)⟩⟩
  finiteWindows := fun r => by
    refine (Finset.Icc (-(r : ℤ) - 1, -(r : ℤ) - 1) ((r : ℤ), (r : ℤ))).finite_toSet.subset ?_
    rintro ⟨i, j⟩ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨⟨bw1, bw2⟩, ⟨bw3, bw4⟩⟩⟩
    dsimp only at hx1 hx2 hy1 hy2 bw1 bw2 bw3 bw4
    simp only [Finset.mem_coe, Finset.mem_Icc, Prod.le_def]
    constructor <;> constructor
    · exact_mod_cast (by push_cast; linarith : ((-(r : ℤ) - 1 : ℤ) : ℝ) ≤ (i : ℝ))
    · exact_mod_cast (by push_cast; linarith : ((-(r : ℤ) - 1 : ℤ) : ℝ) ≤ (j : ℝ))
    · exact_mod_cast (by linarith : (i : ℝ) ≤ (r : ℝ))
    · exact_mod_cast (by linarith : (j : ℝ) ≤ (r : ℝ))

private lemma mem_planeTiling_window (T : PlaneTiling) (r : ℕ) (c : T.Cell) :
    c ∈ T.window r ↔ ((T.tile c).region ∩ windowBox r).Nonempty :=
  Set.Finite.mem_toFinset (T.finiteWindows r)

private lemma sqTiling_window (r : ℕ) :
    sqTiling.window r = Finset.Icc (-(r : ℤ) - 1, -(r : ℤ) - 1) ((r : ℤ), (r : ℤ)) := by
  apply Finset.ext; rintro ⟨i, j⟩
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨⟨bw1, bw2⟩, ⟨bw3, bw4⟩⟩⟩ :=
      (Set.Finite.mem_toFinset (sqTiling.finiteWindows r)).mp h
    dsimp only at hx1 hx2 hy1 hy2 bw1 bw2 bw3 bw4
    exact (Finset.mem_Icc (a := (-(r : ℤ) - 1, -(r : ℤ) - 1)) (b := ((r : ℤ), (r : ℤ)))).mpr
      ⟨⟨by exact_mod_cast (by push_cast; linarith : ((-(r : ℤ) - 1 : ℤ) : ℝ) ≤ i),
            by exact_mod_cast (by push_cast; linarith : ((-(r : ℤ) - 1 : ℤ) : ℝ) ≤ j)⟩,
           ⟨by exact_mod_cast (by linarith : (i : ℝ) ≤ r),
            by exact_mod_cast (by linarith : (j : ℝ) ≤ r)⟩⟩
  · intro h
    obtain ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩ := (Finset.mem_Icc (a := (-(r : ℤ) - 1, -(r : ℤ) - 1)) (b := ((r : ℤ), (r : ℤ)))).mp h
    refine (Set.Finite.mem_toFinset (sqTiling.finiteWindows r)).mpr
      ⟨(max (i : ℝ) (-(r : ℝ)), max (j : ℝ) (-(r : ℝ))),
        ⟨⟨le_max_left _ _, max_le (by linarith) (by exact_mod_cast (by omega : -(r : ℤ) ≤ i + 1))⟩,
         ⟨le_max_left _ _, max_le (by linarith) (by exact_mod_cast (by omega : -(r : ℤ) ≤ j + 1))⟩⟩,
        ⟨⟨le_max_right _ _, le_max_right _ _⟩,
         ⟨by dsimp only at hi2 ⊢; exact max_le (by exact_mod_cast hi2) (by linarith),
          by dsimp only at hj2 ⊢; exact max_le (by exact_mod_cast hj2) (by linarith)⟩⟩⟩

/-- Adjacency in `sqTiling.dual`: 4-neighbor grid `ℤ²`. -/
private lemma sqTiling_adj_iff (p q : ℤ × ℤ) :
    sqTiling.dual.Adj p q ↔
      (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
      (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)) := by
  constructor
  · rintro ⟨hne, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hsub⟩
    have ha := hsub (left_mem_segment ℝ _ _)
    have hb := hsub (right_mem_segment ℝ _ _)
    simp only [mem_inter, sqTiling, rectTile, rectSet, Set.mem_prod, Set.mem_Icc] at ha hb
    rcases ha with ⟨⟨⟨ha1, ha2⟩, ⟨ha3, ha4⟩⟩, ⟨⟨ha5, ha6⟩, ⟨ha7, ha8⟩⟩⟩
    rcases hb with ⟨⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩, ⟨⟨hb5, hb6⟩, ⟨hb7, hb8⟩⟩⟩
    have hix : p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 := by
      exact ⟨by exact_mod_cast (by linarith : (p.1 : ℝ) - 1 ≤ q.1),
             by exact_mod_cast (by linarith : (q.1 : ℝ) ≤ p.1 + 1)⟩
    have hiy : p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 := by
      exact ⟨by exact_mod_cast (by linarith : (p.2 : ℝ) - 1 ≤ q.2),
             by exact_mod_cast (by linarith : (q.2 : ℝ) ≤ p.2 + 1)⟩
    by_cases heqx : p.1 = q.1
    · left; refine ⟨heqx, ?_⟩
      by_contra hc; push Not at hc
      have : p.2 = q.2 := by omega
      exact hne (Prod.ext heqx this)
    · by_cases heqy : p.2 = q.2
      · right; refine ⟨heqy, ?_⟩; omega
      · exfalso
        have hax : ax = bx := by
          have hx1 : p.1 = q.1 + 1 ∨ q.1 = p.1 + 1 := by omega
          rcases hx1 with hx1 | hx1
          · have : (p.1 : ℝ) = (q.1 : ℝ) + 1 := by exact_mod_cast hx1
            linarith
          · have : (q.1 : ℝ) = (p.1 : ℝ) + 1 := by exact_mod_cast hx1
            linarith
        have hay : ay = by_ := by
          have hy1 : p.2 = q.2 + 1 ∨ q.2 = p.2 + 1 := by omega
          rcases hy1 with hy1 | hy1
          · have : (p.2 : ℝ) = (q.2 : ℝ) + 1 := by exact_mod_cast hy1
            linarith
          · have : (q.2 : ℝ) = (p.2 : ℝ) + 1 := by exact_mod_cast hy1
            linarith
        exact hab (Prod.ext hax hay)
  · intro h
    rcases h with ⟨heqx, heqy | heqy⟩ | ⟨heqy, heqx | heqx⟩
    · refine ⟨by intro e; rw [e] at heqy; omega, ((p.1 : ℝ), (p.2 : ℝ)), ((p.1 : ℝ) + 1, (p.2 : ℝ)),
        by intro e; have := congrArg Prod.fst e; linarith, fun x hx => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (seg_horiz_mem (by linarith)).mp hx
      have hx' : (p.1 : ℝ) = q.1 := by exact_mod_cast heqx
      have hy' : (p.2 : ℝ) = q.2 + 1 := by exact_mod_cast heqy
      simp only [mem_inter, sqTiling, rectTile, rectSet, mem_prod, Set.mem_Icc]
      exact ⟨⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · refine ⟨by intro e; rw [e] at heqy; omega, ((p.1 : ℝ), (p.2 : ℝ) + 1), ((p.1 : ℝ) + 1, (p.2 : ℝ) + 1),
        by intro e; have := congrArg Prod.fst e; linarith, fun x hx => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (seg_horiz_mem (by linarith)).mp hx
      have hx' : (p.1 : ℝ) = q.1 := by exact_mod_cast heqx
      have hy' : (q.2 : ℝ) = p.2 + 1 := by exact_mod_cast heqy
      simp only [mem_inter, sqTiling, rectTile, rectSet, mem_prod, Set.mem_Icc]
      exact ⟨⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · refine ⟨by intro e; rw [e] at heqx; omega, ((p.1 : ℝ), (p.2 : ℝ)), ((p.1 : ℝ), (p.2 : ℝ) + 1),
        by intro e; have := congrArg Prod.snd e; linarith, fun x hx => ?_⟩
      obtain ⟨h1, ⟨h2, h3⟩⟩ := (seg_vert_mem (by linarith)).mp hx
      have hx' : (p.1 : ℝ) = q.1 + 1 := by exact_mod_cast heqx
      have hy' : (p.2 : ℝ) = q.2 := by exact_mod_cast heqy
      simp only [mem_inter, sqTiling, rectTile, rectSet, mem_prod, Set.mem_Icc]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h2, h3⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    · refine ⟨by intro e; rw [e] at heqx; omega, ((p.1 : ℝ) + 1, (p.2 : ℝ)), ((p.1 : ℝ) + 1, (p.2 : ℝ) + 1),
        by intro e; have := congrArg Prod.snd e; linarith, fun x hx => ?_⟩
      obtain ⟨h1, ⟨h2, h3⟩⟩ := (seg_vert_mem (by linarith)).mp hx
      have hx' : (q.1 : ℝ) = p.1 + 1 := by exact_mod_cast heqx
      have hy' : (p.2 : ℝ) = q.2 := by exact_mod_cast heqy
      simp only [mem_inter, sqTiling, rectTile, rectSet, mem_prod, Set.mem_Icc]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h2, h3⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma sqTiling_cornerMean (r : ℕ) : sqTiling.cornerMean r = 4 := by
  unfold PlaneTiling.cornerMean
  dsimp only
  set cells : Finset (ℤ × ℤ) := sqTiling.window r
  set corners : Finset Plane :=
    (cells.biUnion (fun i => Finset.univ.image (sqTiling.tile i).polygon.vertices)).filter
      (fun x => x ∈ windowBox r)
  have hne : corners.Nonempty := by
    refine ⟨((0 : ℝ), (0 : ℝ)), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(0, 0), ?_, ?_⟩, ?_⟩⟩
    · refine (mem_planeTiling_window sqTiling r (0, 0)).mpr ⟨((0 : ℝ), (0 : ℝ)), ?_, ?_⟩
      · simp [sqTiling, rectTile, rectSet]
      · simp [windowBox, Prod.le_def]
    · exact Finset.mem_image.mpr ⟨⟨0, by simp [sqTiling, rectTile]⟩, Finset.mem_univ _,
        by simp [sqTiling, rectTile, rectV]⟩
    · simp [windowBox, Prod.le_def]
  have hval : ∀ x ∈ corners, (cells.filter fun i => x ∈ (sqTiling.tile i).region).card = 4 := by
    intro x hx
    obtain ⟨hxc, hxw⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨i, j⟩, hij, hxv⟩ := Finset.mem_biUnion.mp hxc
    obtain ⟨a, _, hxa⟩ := Finset.mem_image.mp hxv
    have hint : ∃ m n : ℤ, -(r : ℤ) ≤ m ∧ m ≤ r ∧ -(r : ℤ) ≤ n ∧ n ≤ r ∧ x = ((m : ℝ), (n : ℝ)) := by
      have ha_lt : a.val < 4 := a.isLt
      have ha_eq : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
      rcases ha_eq with h0 | h1 | h2 | h3
      · have : x = ((i : ℝ), (j : ℝ)) := by
          rw [← hxa]; change rectV i (i + 1) j (j + 1) ⟨a.val, ha_lt⟩ = _
          simp [h0, rectV]
        subst this
        simp only [windowBox, Set.mem_Icc, Prod.le_def] at hxw
        exact ⟨i, j, by exact_mod_cast hxw.1.1, by exact_mod_cast hxw.2.1,
          by exact_mod_cast hxw.1.2, by exact_mod_cast hxw.2.2, rfl⟩
      · have : x = ((i : ℝ) + 1, (j : ℝ)) := by
          rw [← hxa]; change rectV i (i + 1) j (j + 1) ⟨a.val, ha_lt⟩ = _
          simp [h1, rectV]
        subst this
        simp only [windowBox, Set.mem_Icc, Prod.le_def] at hxw
        have hx1 : (-(r : ℤ) : ℝ) ≤ (i + 1 : ℤ) := by push_cast; exact hxw.1.1
        have hx2 : ((i + 1 : ℤ) : ℝ) ≤ (r : ℤ) := by push_cast; exact hxw.2.1
        exact ⟨i + 1, j, by exact_mod_cast hx1, by exact_mod_cast hx2,
          by exact_mod_cast hxw.1.2, by exact_mod_cast hxw.2.2, by push_cast; rfl⟩
      · have : x = ((i : ℝ) + 1, (j : ℝ) + 1) := by
          rw [← hxa]; change rectV i (i + 1) j (j + 1) ⟨a.val, ha_lt⟩ = _
          simp [h2, rectV]
        subst this
        simp only [windowBox, Set.mem_Icc, Prod.le_def] at hxw
        have hx1 : (-(r : ℤ) : ℝ) ≤ (i + 1 : ℤ) := by push_cast; exact hxw.1.1
        have hx2 : ((i + 1 : ℤ) : ℝ) ≤ (r : ℤ) := by push_cast; exact hxw.2.1
        have hy1 : (-(r : ℤ) : ℝ) ≤ (j + 1 : ℤ) := by push_cast; exact hxw.1.2
        have hy2 : ((j + 1 : ℤ) : ℝ) ≤ (r : ℤ) := by push_cast; exact hxw.2.2
        exact ⟨i + 1, j + 1, by exact_mod_cast hx1, by exact_mod_cast hx2,
          by exact_mod_cast hy1, by exact_mod_cast hy2, by push_cast; rfl⟩
      · have : x = ((i : ℝ), (j : ℝ) + 1) := by
          rw [← hxa]; change rectV i (i + 1) j (j + 1) ⟨a.val, ha_lt⟩ = _
          simp [h3, rectV]
        subst this
        simp only [windowBox, Set.mem_Icc, Prod.le_def] at hxw
        have hy1 : (-(r : ℤ) : ℝ) ≤ (j + 1 : ℤ) := by push_cast; exact hxw.1.2
        have hy2 : ((j + 1 : ℤ) : ℝ) ≤ (r : ℤ) := by push_cast; exact hxw.2.2
        exact ⟨i, j + 1, by exact_mod_cast hxw.1.1, by exact_mod_cast hxw.2.1,
          by exact_mod_cast hy1, by exact_mod_cast hy2, by push_cast; rfl⟩
    obtain ⟨m, n, hm1, hm2, hn1, hn2, rfl⟩ := hint
    let f4 : Fin 4 → ℤ × ℤ := fun k => match k with
      | 0 => (m - 1, n - 1) | 1 => (m - 1, n) | 2 => (m, n - 1) | 3 => (m, n)
    have hf4_inj : Function.Injective f4 := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [f4, Prod.mk.injEq] at hxy <;> first | rfl | omega
    have hbij : (cells.filter (fun p => ((m : ℝ), (n : ℝ)) ∈ (sqTiling.tile p).region)).card =
        (Finset.univ : Finset (Fin 4)).card := by
      refine (Finset.card_bij (fun k _ => f4 k) ?_ (fun a _ b _ h => hf4_inj h) ?_).symm
      · intro k _
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [show cells = sqTiling.window r from rfl, sqTiling_window]
          fin_cases k <;> exact Finset.mem_Icc.mpr ⟨⟨by dsimp [f4]; omega, by dsimp [f4]; omega⟩, ⟨by dsimp [f4]; omega, by dsimp [f4]; omega⟩⟩
        · fin_cases k <;> exact ⟨⟨by dsimp [f4]; push_cast; linarith, by dsimp [f4]; push_cast; linarith⟩,
            ⟨by dsimp [f4]; push_cast; linarith, by dsimp [f4]; push_cast; linarith⟩⟩
      · rintro ⟨p1, p2⟩ hp
        have ⟨_, hreg⟩ := Finset.mem_filter.mp hp
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hreg
        dsimp only at h1 h2 h3 h4
        have a1 : p1 ≤ m := by exact_mod_cast h1
        have a2 : m ≤ p1 + 1 := by exact_mod_cast h2
        have a3 : p2 ≤ n := by exact_mod_cast h3
        have a4 : n ≤ p2 + 1 := by exact_mod_cast h4
        have hor : (p1 = m - 1 ∧ p2 = n - 1) ∨ (p1 = m - 1 ∧ p2 = n) ∨
            (p1 = m ∧ p2 = n - 1) ∨ (p1 = m ∧ p2 = n) := by omega
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ x ∈ corners, (((cells.filter fun i => x ∈ (sqTiling.tile i).region).card : ℕ) : ℚ)) =
      4 * corners.card := by
    rw [Finset.sum_congr rfl fun x hx => by rw [hval x hx]]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  change (∑ x ∈ corners, (((cells.filter fun i => x ∈ (sqTiling.tile i).region).card : ℕ) : ℚ)) / corners.card = 4
  rw [hsum]
  have hcne : (corners.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
  field_simp [hcne]

private lemma sqTiling_hasCornerMean : HasCornerMean sqTiling 4 := by
  unfold HasCornerMean
  simp_rw [sqTiling_cornerMean]
  push_cast
  exact tendsto_const_nhds

private lemma sqTiling_deg_le (r : ℕ) (v : ↥(sqTiling.window r)) :
    ((sqTiling.patch r).neighborFinset v).card ≤ 4 := by
  let f : Fin 4 → ℤ × ℤ :=
    ![(v.1.1, v.1.2 + 1), (v.1.1, v.1.2 - 1), (v.1.1 + 1, v.1.2), (v.1.1 - 1, v.1.2)]
  refine (Finset.card_le_card_of_injOn (t := Finset.univ.image f) Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)).trans ?_
  · intro w hw
    have hadj : sqTiling.dual.Adj v.1 w.1 := (SimpleGraph.mem_neighborFinset (sqTiling.patch r) v w).mp hw
    have hadj' := (sqTiling_adj_iff v.1 w.1).mp hadj
    refine Finset.mem_image.mpr ?_
    rcases hadj' with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨1, Finset.mem_univ _, Prod.ext h1 (by dsimp [f]; omega)⟩
    · exact ⟨0, Finset.mem_univ _, Prod.ext h1 (by dsimp [f]; omega)⟩
    · exact ⟨3, Finset.mem_univ _, Prod.ext (by dsimp [f]; omega) h1⟩
    · exact ⟨2, Finset.mem_univ _, Prod.ext (by dsimp [f]; omega) h1⟩
  · exact Finset.card_image_le.trans (by simp)

private lemma sqTiling_bulk_params (r R : ℕ) (v : ↥(sqTiling.window r))
    (h1 : -(r : ℤ) + 2 ≤ v.1.1) (h2 : v.1.1 ≤ (r : ℤ) - 3)
    (h3 : -(r : ℤ) + 2 ≤ v.1.2) (h4 : v.1.2 ≤ (r : ℤ) - 3) :
    ((sqTiling.patch r).neighborFinset v).card = 4 ∧
    p2Count (sqTiling.patch r) v = 12 := by
  have hmem : ∀ i j : ℤ, -(r : ℤ) - 1 ≤ i → i ≤ r → -(r : ℤ) - 1 ≤ j → j ≤ r →
      (i, j) ∈ sqTiling.window r := by
    intro i j a1 a2 a3 a4; rw [sqTiling_window]
    exact Finset.mem_Icc.mpr ⟨⟨a1, a3⟩, ⟨a2, a4⟩⟩
  have hnbr : ∀ u : ↥(sqTiling.window r),
      -(r : ℤ) ≤ u.1.1 → u.1.1 ≤ (r : ℤ) - 1 → -(r : ℤ) ≤ u.1.2 → u.1.2 ≤ (r : ℤ) - 1 →
      ((sqTiling.patch r).neighborFinset u).card = 4 := by
    intro u a1 a2 a3 a4
    let g : Fin 4 → ↥(sqTiling.window r) := fun i => match i with
      | 0 => ⟨(u.1.1, u.1.2 + 1), hmem _ _ (by omega) (by omega) (by omega) (by omega)⟩
      | 1 => ⟨(u.1.1, u.1.2 - 1), hmem _ _ (by omega) (by omega) (by omega) (by omega)⟩
      | 2 => ⟨(u.1.1 + 1, u.1.2), hmem _ _ (by omega) (by omega) (by omega) (by omega)⟩
      | 3 => ⟨(u.1.1 - 1, u.1.2), hmem _ _ (by omega) (by omega) (by omega) (by omega)⟩
    have hginj : Function.Injective g := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have h := congr_arg Subtype.val hxy
      match x, y with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
        dsimp [g] at h; have := congr_arg Prod.fst h; have := congr_arg Prod.snd h; exfalso; omega
    have heq : (sqTiling.patch r).neighborFinset u = Finset.univ.image g := by
      ext w
      constructor
      · intro hw
        have hadj : sqTiling.dual.Adj u.1 w.1 := (SimpleGraph.mem_neighborFinset (sqTiling.patch r) u w).mp hw
        have hadj' := (sqTiling_adj_iff u.1 w.1).mp hadj
        refine Finset.mem_image.mpr ?_
        rcases hadj' with ⟨x, y | y⟩ | ⟨x, y | y⟩
        · exact ⟨1, Finset.mem_univ _, Subtype.ext (Prod.ext x (by dsimp [g]; omega))⟩
        · exact ⟨0, Finset.mem_univ _, Subtype.ext (Prod.ext x (by dsimp [g]; omega))⟩
        · exact ⟨3, Finset.mem_univ _, Subtype.ext (Prod.ext (by dsimp [g]; omega) x)⟩
        · exact ⟨2, Finset.mem_univ _, Subtype.ext (Prod.ext (by dsimp [g]; omega) x)⟩
      · intro hw
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
        refine (SimpleGraph.mem_neighborFinset (sqTiling.patch r) u (g x)).mpr ?_
        change sqTiling.dual.Adj u.1 (g x).1
        apply (sqTiling_adj_iff u.1 (g x).1).mpr
        fin_cases x
        · exact Or.inl ⟨rfl, Or.inr (by dsimp [g])⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp [g]; omega)⟩
        · exact Or.inr ⟨rfl, Or.inr (by dsimp [g])⟩
        · exact Or.inr ⟨rfl, Or.inl (by dsimp [g]; omega)⟩
    rw [heq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hd_v := hnbr v (by omega) (by omega) (by omega) (by omega)
  refine ⟨hd_v, ?_⟩
  rw [p2Count_eq_nbr_sum]
  have hterm : ∀ u ∈ (sqTiling.patch r).neighborFinset v,
      (((sqTiling.patch r).neighborFinset u).card - 1 -
        ((sqTiling.patch r).neighborFinset v ∩ (sqTiling.patch r).neighborFinset u).card) = 3 := by
    intro u hu
    have hadj : sqTiling.dual.Adj v.1 u.1 := (SimpleGraph.mem_neighborFinset (sqTiling.patch r) v u).mp hu
    have hadj' := (sqTiling_adj_iff v.1 u.1).mp hadj
    have hdu : ((sqTiling.patch r).neighborFinset u).card = 4 := by
      rcases hadj' with ⟨x, y | y⟩ | ⟨x, y | y⟩ <;> exact hnbr u (by omega) (by omega) (by omega) (by omega)
    have htri : (sqTiling.patch r).neighborFinset v ∩ (sqTiling.patch r).neighborFinset u = ∅ := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
      intro hw1 hw2
      have a1 := (sqTiling_adj_iff v.1 w.1).mp hw1
      have a2 := (sqTiling_adj_iff u.1 w.1).mp hw2
      rcases hadj' with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
        rcases a1 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
        rcases a2 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
    rw [hdu, htri]; simp
  have hsum : ∑ u ∈ (sqTiling.patch r).neighborFinset v,
      (((sqTiling.patch r).neighborFinset u).card - 1 -
        ((sqTiling.patch r).neighborFinset v ∩ (sqTiling.patch r).neighborFinset u).card) = 12 := by
    calc ∑ u ∈ (sqTiling.patch r).neighborFinset v, _
        = ∑ _u ∈ (sqTiling.patch r).neighborFinset v, (3 : ℕ) :=
          Finset.sum_congr rfl (fun u hu => hterm u hu)
      _ = ((sqTiling.patch r).neighborFinset v).card * 3 := by simp
      _ = 12 := by rw [hd_v]
  convert hsum

end SquareGrid

/-! ## Section 4: Tiling `U` (integer-scaled brick wall `x ≤ 0` + right triangles `x ≥ 0`) -/

section BrickTriTiling

/-- Cell index for the integer-scaled hybrid tiling `U`. -/
inductive UCell : Type
  | brick (i j : ℤ) (hi : i < 0)
  | triL (i j : ℤ) (hi : 0 ≤ i)
  | triU (i j : ℤ) (hi : 0 ≤ i)
  deriving DecidableEq

/-- Exact closed region of a cell in `U` (all vertices are integers!). -/
private noncomputable def uTile : UCell → Tile
  | .brick i j hi =>
    if j % 2 = 0 then
      rectTile (2 * i) (2 * i + 2) (2 * j) (2 * j + 2) (by linarith) (by linarith)
    else if i = -1 then
      rectTile (-1) 0 (2 * j) (2 * j + 2) (by norm_num) (by linarith)
    else
      rectTile (2 * i + 1) (2 * i + 3) (2 * j) (2 * j + 2) (by linarith) (by linarith)
  | .triL i j _ =>
    -- Scale triLTile (i, j) by 2 in both x and y via a tiny scaled constructor
    { sideCount := 3
      atLeastThree := le_rfl
      polygon := ⟨![((2 * i : ℝ), (2 * j : ℝ)), ((2 * i + 2 : ℝ), (2 * j : ℝ)),
                    ((2 * i + 2 : ℝ), (2 * j + 2 : ℝ))]⟩
      distinctCorners := by
        intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> linarith
      genuineCorners := by
        intro a; fin_cases a <;> refine not_collinear_triple_rect ?_ <;>
          simp [finRotate_three]
      region := {p | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧
        p.2 - 2 * j ≤ p.1 - 2 * i}
      closedDisk := closedDisk_of_convex
        (by
          intro p hp q hq a b ha hb hab
          simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hp hq ⊢
          have h1a := mul_le_mul_of_nonneg_left hp.1 ha
          have h1b := mul_le_mul_of_nonneg_left hq.1 hb
          have h2a := mul_le_mul_of_nonneg_left hp.2.1 ha
          have h2b := mul_le_mul_of_nonneg_left hq.2.1 hb
          have h3a := mul_le_mul_of_nonneg_left hp.2.2.1 ha
          have h3b := mul_le_mul_of_nonneg_left hq.2.2.1 hb
          have h4a := mul_le_mul_of_nonneg_left hp.2.2.2 ha
          have h4b := mul_le_mul_of_nonneg_left hq.2.2.2 hb
          have hs : a * (2 * (i : ℝ)) + b * (2 * i) = 2 * i := by rw [← add_mul, hab, one_mul]
          have hs2 : a * (2 * (i : ℝ) + 2) + b * (2 * i + 2) = 2 * i + 2 := by rw [← add_mul, hab, one_mul]
          have hsy : a * (2 * (j : ℝ)) + b * (2 * j) = 2 * j := by rw [← add_mul, hab, one_mul]
          have hsy2 : a * (2 * (j : ℝ) + 2) + b * (2 * j + 2) = 2 * j + 2 := by rw [← add_mul, hab, one_mul]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
        ⟨(2 * (i : ℝ) + 4 / 3, 2 * (j : ℝ) + 2 / 3), mem_interior_iff_mem_nhds.mpr (by
          rw [Metric.mem_nhds_iff]; refine ⟨1 / 6, by norm_num, fun p hp => ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq] at hp
          simp only [Real.dist_eq] at hp
          have hx := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
          have hy := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
        (by
          refine ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_const continuous_snd).inter
                (isClosed_le (continuous_snd.sub continuous_const) (continuous_fst.sub continuous_const))))))
        (by
          refine Metric.isBounded_iff_subset_ball ((2 * i : ℝ), (2 * j : ℝ)) |>.mpr ⟨3, fun p hp => ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq]; simp only [Real.dist_eq]
          exact max_lt (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩)
            (abs_lt.mpr ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2, hp.2.1]⟩))
      regularRegion := by
        have hconv : Convex ℝ {p : Plane | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧
            p.2 - 2 * j ≤ p.1 - 2 * i} := by
          intro p hp q hq a b ha hb hab
          simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hp hq ⊢
          have h1a := mul_le_mul_of_nonneg_left hp.1 ha
          have h1b := mul_le_mul_of_nonneg_left hq.1 hb
          have h2a := mul_le_mul_of_nonneg_left hp.2.1 ha
          have h2b := mul_le_mul_of_nonneg_left hq.2.1 hb
          have h3a := mul_le_mul_of_nonneg_left hp.2.2.1 ha
          have h3b := mul_le_mul_of_nonneg_left hq.2.2.1 hb
          have h4a := mul_le_mul_of_nonneg_left hp.2.2.2 ha
          have h4b := mul_le_mul_of_nonneg_left hq.2.2.2 hb
          have hs : a * (2 * (i : ℝ)) + b * (2 * i) = 2 * i := by rw [← add_mul, hab, one_mul]
          have hs2 : a * (2 * (i : ℝ) + 2) + b * (2 * i + 2) = 2 * i + 2 := by rw [← add_mul, hab, one_mul]
          have hsy : a * (2 * (j : ℝ)) + b * (2 * j) = 2 * j := by rw [← add_mul, hab, one_mul]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hcl : IsClosed {p : Plane | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧
            p.2 - 2 * j ≤ p.1 - 2 * i} :=
          ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_const continuous_snd).inter
                (isClosed_le (continuous_snd.sub continuous_const) (continuous_fst.sub continuous_const)))))
        have hint : (2 * (i : ℝ) + 4 / 3, 2 * (j : ℝ) + 2 / 3) ∈
            interior {p : Plane | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧
              p.2 - 2 * j ≤ p.1 - 2 * i} :=
          mem_interior_iff_mem_nhds.mpr (by
            rw [Metric.mem_nhds_iff]; refine ⟨1 / 6, by norm_num, fun p hp => ?_⟩
            rw [Metric.mem_ball, Prod.dist_eq] at hp; simp only [Real.dist_eq] at hp
            have hx := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
            have hy := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
        rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩, hcl.closure_eq]
      boundaryEq := by
        set S : Set Plane := {p | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧
          p.2 - 2 * j ≤ p.1 - 2 * i}
        set O : Set Plane := {p | (2 * i : ℝ) < p.1 ∧ p.1 < 2 * i + 2 ∧ (2 * j : ℝ) < p.2 ∧
          p.2 - 2 * j < p.1 - 2 * i}
        have hcl : IsClosed S :=
          ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_const continuous_snd).inter
                (isClosed_le (continuous_snd.sub continuous_const) (continuous_fst.sub continuous_const)))))
        have hint : interior S = O := by
          apply Set.Subset.antisymm
          · intro p hp
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
            obtain ⟨ε, hε, hs⟩ := hp
            have h := fun (dx dy : ℝ) (hx : |dx| < ε) (hy : |dy| < ε) =>
              hs (show (p.1 + dx, p.2 + dy) ∈ Metric.ball p ε by
                rw [Metric.mem_ball, Prod.dist_eq]; simp only [Real.dist_eq, add_sub_cancel_left]
                exact max_lt hx hy)
            have h1 := (h (-ε / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith) (by simp; linarith)).1
            have h2 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.1
            have h3 := (h 0 (-ε / 2) (by simp; linarith) (by rw [abs_of_neg (by linarith)]; linarith)).2.2.1
            have h4 := (h 0 (ε / 2) (by simp; linarith) (by rw [abs_of_pos (by linarith)]; linarith)).2.2.2
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · exact interior_maximal (fun p ⟨a, b, c, d⟩ => ⟨le_of_lt a, le_of_lt b, le_of_lt c, le_of_lt d⟩)
              ((isOpen_lt continuous_const continuous_fst).inter
                ((isOpen_lt continuous_fst continuous_const).inter
                  ((isOpen_lt continuous_const continuous_snd).inter
                    (isOpen_lt (continuous_snd.sub continuous_const) (continuous_fst.sub continuous_const)))))
        rw [frontier, hcl.closure_eq, hint]
        ext p
        simp only [Set.mem_sdiff, S, O, mem_ofPred_eq, mem_iUnion, Polygon.boundary, Polygon.edgeSet,
          finRotate_three, affineSegment_eq_segment]
        have hdiag : p ∈ segment ℝ ((2 * i : ℝ), (2 * j : ℝ)) (2 * i + 2, 2 * j + 2) ↔
            (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 - 2 * j = p.1 - 2 * i := by
          rw [mem_segment_iff]; constructor
          · rintro ⟨t, s, ht, hs, hts, rfl⟩
            simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            have h1 : t * (2 * (i : ℝ)) + s * (2 * i + 2) = 2 * i + 2 * s := by
              have : (t + s) * (2 * (i : ℝ)) = 2 * i := by rw [hts, one_mul]
              linarith
            have h2 : t * (2 * (j : ℝ)) + s * (2 * j + 2) = 2 * j + 2 * s := by
              have : (t + s) * (2 * (j : ℝ)) = 2 * j := by rw [hts, one_mul]
              linarith
            exact ⟨by linarith, by linarith, by linarith⟩
          · rintro ⟨h1, h2, he⟩
            let s := (p.1 - 2 * i) / 2
            refine ⟨1 - s, s, by dsimp [s]; linarith, by dsimp [s]; linarith, by ring, ?_⟩
            ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, s] <;> linarith
        constructor
        · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
          by_cases e1 : p.2 = 2 * j
          · exact ⟨0, (seg_horiz_mem (by linarith)).mpr ⟨⟨h1, h2⟩, e1⟩⟩
          · by_cases e2 : p.1 = 2 * i + 2
            · exact ⟨1, (seg_vert_mem (by linarith)).mpr ⟨e2, ⟨h3, by linarith⟩⟩⟩
            · have e3 : p.2 - 2 * j = p.1 - 2 * i := by
                by_contra e3'
                exact hnot ⟨lt_of_le_of_ne h1 fun e => e1 (by linarith), lt_of_le_of_ne h2 e2,
                  lt_of_le_of_ne h3 (Ne.symm e1), lt_of_le_of_ne h4 e3'⟩
              refine ⟨2, ?_⟩; rw [segment_symm]; exact hdiag.mpr ⟨h1, h2, e3⟩
        · rintro ⟨a, ha⟩
          fin_cases a
          · simp only at ha; obtain ⟨⟨h1, h2⟩, e1⟩ := (seg_horiz_mem (by linarith)).mp ha
            exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
          · simp only at ha; obtain ⟨e2, ⟨h1, h2⟩⟩ := (seg_vert_mem (by linarith)).mp ha
            exact ⟨⟨by linarith, by linarith, h1, by linarith⟩, fun h => by linarith [h.2.1]⟩
          · simp only at ha; rw [segment_symm] at ha; obtain ⟨h1, h2, e3⟩ := hdiag.mp ha
            exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.2]⟩ }
  | .triU i j _ =>
    { sideCount := 3
      atLeastThree := le_rfl
      polygon := ⟨![((2 * i : ℝ), (2 * j : ℝ)), ((2 * i + 2 : ℝ), (2 * j + 2 : ℝ)),
                    ((2 * i : ℝ), (2 * j + 2 : ℝ))]⟩
      distinctCorners := by
        intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> linarith
      genuineCorners := by
        intro a; fin_cases a <;> refine not_collinear_triple_rect ?_ <;>
          simp [finRotate_three]
      region := {p | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 ≤ 2 * j + 2 ∧
        p.1 - 2 * i ≤ p.2 - 2 * j}
      closedDisk := closedDisk_of_convex
        (by
          intro p hp q hq a b ha hb hab
          simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hp hq ⊢
          have h1a := mul_le_mul_of_nonneg_left hp.1 ha
          have h1b := mul_le_mul_of_nonneg_left hq.1 hb
          have h2a := mul_le_mul_of_nonneg_left hp.2.1 ha
          have h2b := mul_le_mul_of_nonneg_left hq.2.1 hb
          have h3a := mul_le_mul_of_nonneg_left hp.2.2.1 ha
          have h3b := mul_le_mul_of_nonneg_left hq.2.2.1 hb
          have h4a := mul_le_mul_of_nonneg_left hp.2.2.2 ha
          have h4b := mul_le_mul_of_nonneg_left hq.2.2.2 hb
          have hs : a * (2 * (i : ℝ)) + b * (2 * i) = 2 * i := by rw [← add_mul, hab, one_mul]
          have hs2 : a * (2 * (i : ℝ) + 2) + b * (2 * i + 2) = 2 * i + 2 := by rw [← add_mul, hab, one_mul]
          have hsy : a * (2 * (j : ℝ)) + b * (2 * j) = 2 * j := by rw [← add_mul, hab, one_mul]
          have hsy2 : a * (2 * (j : ℝ) + 2) + b * (2 * j + 2) = 2 * j + 2 := by rw [← add_mul, hab, one_mul]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
        ⟨(2 * (i : ℝ) + 2 / 3, 2 * (j : ℝ) + 4 / 3), mem_interior_iff_mem_nhds.mpr (by
          rw [Metric.mem_nhds_iff]; refine ⟨1 / 6, by norm_num, fun p hp => ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq] at hp; simp only [Real.dist_eq] at hp
          have hx := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
          have hy := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
        (by
          refine ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_snd continuous_const).inter
                (isClosed_le (continuous_fst.sub continuous_const) (continuous_snd.sub continuous_const))))))
        (by
          refine Metric.isBounded_iff_subset_ball ((2 * i : ℝ), (2 * j : ℝ)) |>.mpr ⟨3, fun p hp => ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq]; simp only [Real.dist_eq]
          exact max_lt (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩)
            (abs_lt.mpr ⟨by linarith [hp.1, hp.2.2.2], by linarith [hp.2.2.1]⟩))
      regularRegion := by
        have hconv : Convex ℝ {p : Plane | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 ≤ 2 * j + 2 ∧
            p.1 - 2 * i ≤ p.2 - 2 * j} := by
          intro p hp q hq a b ha hb hab
          simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hp hq ⊢
          have h1a := mul_le_mul_of_nonneg_left hp.1 ha
          have h1b := mul_le_mul_of_nonneg_left hq.1 hb
          have h2a := mul_le_mul_of_nonneg_left hp.2.1 ha
          have h2b := mul_le_mul_of_nonneg_left hq.2.1 hb
          have h3a := mul_le_mul_of_nonneg_left hp.2.2.1 ha
          have h3b := mul_le_mul_of_nonneg_left hq.2.2.1 hb
          have h4a := mul_le_mul_of_nonneg_left hp.2.2.2 ha
          have h4b := mul_le_mul_of_nonneg_left hq.2.2.2 hb
          have hs : a * (2 * (i : ℝ)) + b * (2 * i) = 2 * i := by rw [← add_mul, hab, one_mul]
          have hs2 : a * (2 * (i : ℝ) + 2) + b * (2 * i + 2) = 2 * i + 2 := by rw [← add_mul, hab, one_mul]
          have hsy : a * (2 * (j : ℝ)) + b * (2 * j) = 2 * j := by rw [← add_mul, hab, one_mul]
          have hsy2 : a * (2 * (j : ℝ) + 2) + b * (2 * j + 2) = 2 * j + 2 := by rw [← add_mul, hab, one_mul]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hcl : IsClosed {p : Plane | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 ≤ 2 * j + 2 ∧
            p.1 - 2 * i ≤ p.2 - 2 * j} :=
          ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_snd continuous_const).inter
                (isClosed_le (continuous_fst.sub continuous_const) (continuous_snd.sub continuous_const)))))
        have hint : (2 * (i : ℝ) + 2 / 3, 2 * (j : ℝ) + 4 / 3) ∈
            interior {p : Plane | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 ≤ 2 * j + 2 ∧
              p.1 - 2 * i ≤ p.2 - 2 * j} :=
          mem_interior_iff_mem_nhds.mpr (by
            rw [Metric.mem_nhds_iff]; refine ⟨1 / 6, by norm_num, fun p hp => ?_⟩
            rw [Metric.mem_ball, Prod.dist_eq] at hp; simp only [Real.dist_eq] at hp
            have hx := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp)
            have hy := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp)
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
        rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩, hcl.closure_eq]
      boundaryEq := by
        set S : Set Plane := {p | (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 ≤ 2 * j + 2 ∧
          p.1 - 2 * i ≤ p.2 - 2 * j}
        set O : Set Plane := {p | (2 * i : ℝ) < p.1 ∧ p.1 < 2 * i + 2 ∧ p.2 < 2 * j + 2 ∧
          p.1 - 2 * i < p.2 - 2 * j}
        have hcl : IsClosed S :=
          ((isClosed_le continuous_const continuous_fst).inter
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_snd continuous_const).inter
                (isClosed_le (continuous_fst.sub continuous_const) (continuous_snd.sub continuous_const)))))
        have hint : interior S = O := by
          apply Set.Subset.antisymm
          · intro p hp
            rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
            obtain ⟨ε, hε, hs⟩ := hp
            have h := fun (dx dy : ℝ) (hx : |dx| < ε) (hy : |dy| < ε) =>
              hs (show (p.1 + dx, p.2 + dy) ∈ Metric.ball p ε by
                rw [Metric.mem_ball, Prod.dist_eq]; simp only [Real.dist_eq, add_sub_cancel_left]
                exact max_lt hx hy)
            have h1 := (h (-ε / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith) (by simp; linarith)).1
            have h2 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.1
            have h3 := (h 0 (ε / 2) (by simp; linarith) (by rw [abs_of_pos (by linarith)]; linarith)).2.2.1
            have h4 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.2.2
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · exact interior_maximal (fun p ⟨a, b, c, d⟩ => ⟨le_of_lt a, le_of_lt b, le_of_lt c, le_of_lt d⟩)
              ((isOpen_lt continuous_const continuous_fst).inter
                ((isOpen_lt continuous_fst continuous_const).inter
                  ((isOpen_lt continuous_snd continuous_const).inter
                    (isOpen_lt (continuous_fst.sub continuous_const) (continuous_snd.sub continuous_const)))))
        rw [frontier, hcl.closure_eq, hint]
        ext p
        simp only [Set.mem_sdiff, S, O, mem_ofPred_eq, mem_iUnion, Polygon.boundary, Polygon.edgeSet,
          finRotate_three, affineSegment_eq_segment]
        have hdiag : p ∈ segment ℝ ((2 * i : ℝ), (2 * j : ℝ)) (2 * i + 2, 2 * j + 2) ↔
            (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ p.2 - 2 * j = p.1 - 2 * i := by
          rw [mem_segment_iff]; constructor
          · rintro ⟨t, s, ht, hs, hts, rfl⟩
            simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            have h1 : t * (2 * (i : ℝ)) + s * (2 * i + 2) = 2 * i + 2 * s := by
              have : (t + s) * (2 * (i : ℝ)) = 2 * i := by rw [hts, one_mul]
              linarith
            have h2 : t * (2 * (j : ℝ)) + s * (2 * j + 2) = 2 * j + 2 * s := by
              have : (t + s) * (2 * (j : ℝ)) = 2 * j := by rw [hts, one_mul]
              linarith
            exact ⟨by linarith, by linarith, by linarith⟩
          · rintro ⟨h1, h2, he⟩
            let s := (p.1 - 2 * i) / 2
            refine ⟨1 - s, s, by dsimp [s]; linarith, by dsimp [s]; linarith, by ring, ?_⟩
            ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, s] <;> linarith
        constructor
        · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
          by_cases e1 : p.1 - 2 * i = p.2 - 2 * j
          · exact ⟨0, hdiag.mpr ⟨h1, h2, e1.symm⟩⟩
          · by_cases e2 : p.2 = 2 * j + 2
            · refine ⟨1, ?_⟩; rw [segment_symm]; exact (seg_horiz_mem (by linarith)).mpr ⟨⟨h1, h2⟩, e2⟩
            · have e3 : p.1 = 2 * i := by
                by_contra e3'
                exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm e3'), lt_of_le_of_ne h2 fun e => e2 (by linarith),
                  lt_of_le_of_ne h3 e2, lt_of_le_of_ne h4 e1⟩
              refine ⟨2, ?_⟩; rw [segment_symm]; exact (seg_vert_mem (by linarith)).mpr ⟨e3, ⟨by linarith, h3⟩⟩
        · rintro ⟨a, ha⟩
          fin_cases a
          · simp only at ha; obtain ⟨h1, h2, e1⟩ := hdiag.mp ha
            exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.2]⟩
          · simp only at ha; rw [segment_symm] at ha; obtain ⟨⟨h1, h2⟩, e2⟩ := (seg_horiz_mem (by linarith)).mp ha
            exact ⟨⟨h1, h2, by linarith, by linarith⟩, fun h => by linarith [h.2.2.1]⟩
          · simp only at ha; rw [segment_symm] at ha; obtain ⟨e3, ⟨h1, h2⟩⟩ := (seg_vert_mem (by linarith)).mp ha
            exact ⟨⟨by linarith, by linarith, h2, by linarith⟩, fun h => by linarith [h.1]⟩ }

/-- Bounding x-interval `(x0, x1)` for a brick `i < 0` on row `j`. -/
private def brickX0 (i j : ℤ) : ℤ :=
  if j % 2 = 0 then 2 * i else if i = -1 then -1 else 2 * i + 1

private def brickX1 (i j : ℤ) : ℤ :=
  if j % 2 = 0 then 2 * i + 2 else if i = -1 then 0 else 2 * i + 3

private lemma brick_region_eq (i j : ℤ) (hi : i < 0) :
    (uTile (.brick i j hi)).region =
      rectSet (brickX0 i j) (brickX1 i j) (2 * j) (2 * j + 2) := by
  unfold uTile brickX0 brickX1
  by_cases h1 : j % 2 = 0
  · simp [h1, rectTile]
  · by_cases h2 : i = -1
    · simp [h1, h2, rectTile]
    · simp [h1, h2, rectTile]

private lemma brick_bounds (i j : ℤ) (hi : i < 0) :
    brickX0 i j < brickX1 i j ∧ brickX1 i j ≤ 0 ∧
    2 * i ≤ brickX0 i j ∧ brickX1 i j ≤ 2 * i + 3 := by
  unfold brickX0 brickX1
  split_ifs <;> omega

private lemma uTile_x_bounds (c : UCell) (p : Plane) (hp : p ∈ (uTile c).region) :
    match c with
    | .brick i j _ => (brickX0 i j : ℝ) ≤ p.1 ∧ p.1 ≤ brickX1 i j ∧ (2 * j : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * j + 2
    | .triL i j _ => (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * j + 2
    | .triU i j _ => (2 * i : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * i + 2 ∧ (2 * j : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * j + 2 := by
  cases c with
  | brick i j hi =>
    rw [brick_region_eq] at hp; exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  | triL i j hi =>
    simp only [uTile, mem_ofPred_eq] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2, hp.2.1]⟩
  | triU i j hi =>
    simp only [uTile, mem_ofPred_eq] at hp
    exact ⟨hp.1, hp.2.1, by linarith [hp.1, hp.2.2.2], hp.2.2.1⟩

private lemma uTile_interior_sub_x (c : UCell) (p : Plane) (hp : p ∈ interior (uTile c).region) :
    match c with
    | .brick i j _ => (brickX0 i j : ℝ) < p.1 ∧ p.1 < brickX1 i j ∧ (2 * j : ℝ) < p.2 ∧ p.2 < 2 * j + 2
    | .triL i j _ => (2 * i : ℝ) < p.1 ∧ p.1 < 2 * i + 2 ∧ (2 * j : ℝ) < p.2 ∧ p.2 - 2 * j < p.1 - 2 * i
    | .triU i j _ => (2 * i : ℝ) < p.1 ∧ p.1 < 2 * i + 2 ∧ p.2 < 2 * j + 2 ∧ p.1 - 2 * i < p.2 - 2 * j := by
  cases c with
  | brick i j hi =>
    rw [brick_region_eq, rectSet_interior] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  | triL i j hi =>
    simp only [uTile] at hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hs⟩ := hp
    have h := fun (dx dy : ℝ) (hx : |dx| < ε) (hy : |dy| < ε) =>
      hs (show (p.1 + dx, p.2 + dy) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq]; simp only [Real.dist_eq, add_sub_cancel_left]
        exact max_lt hx hy)
    have h1 := (h (-ε / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith) (by simp; linarith)).1
    have h2 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.1
    have h3 := (h 0 (-ε / 2) (by simp; linarith) (by rw [abs_of_neg (by linarith)]; linarith)).2.2.1
    have h4 := (h 0 (ε / 2) (by simp; linarith) (by rw [abs_of_pos (by linarith)]; linarith)).2.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | triU i j hi =>
    simp only [uTile] at hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hs⟩ := hp
    have h := fun (dx dy : ℝ) (hx : |dx| < ε) (hy : |dy| < ε) =>
      hs (show (p.1 + dx, p.2 + dy) ∈ Metric.ball p ε by
        rw [Metric.mem_ball, Prod.dist_eq]; simp only [Real.dist_eq, add_sub_cancel_left]
        exact max_lt hx hy)
    have h1 := (h (-ε / 2) 0 (by rw [abs_of_neg (by linarith)]; linarith) (by simp; linarith)).1
    have h2 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.1
    have h3 := (h 0 (ε / 2) (by simp; linarith) (by rw [abs_of_pos (by linarith)]; linarith)).2.2.1
    have h4 := (h (ε / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simp; linarith)).2.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Hybrid tiling `U` (`brick` on `x ≤ 0`, diagonal-cut right triangles on `x ≥ 0`). -/
noncomputable def brickTriTiling : PlaneTiling where
  Cell := UCell
  tile := uTile
  disjointInteriors := by
    intro c1 c2 hne
    rw [Set.disjoint_left]
    intro p h1 h2
    cases c1 with
    | brick i1 j1 hi1 =>
      obtain ⟨p1x0, p1x1, p1y0, p1y1⟩ := uTile_interior_sub_x (.brick i1 j1 hi1) p h1
      have hb1 := brick_bounds i1 j1 hi1
      cases c2 with
      | brick i2 j2 hi2 =>
        obtain ⟨p2x0, p2x1, p2y0, p2y1⟩ := uTile_interior_sub_x (.brick i2 j2 hi2) p h2
        have hb2 := brick_bounds i2 j2 hi2
        have hj : j1 = j2 := by
          have : 2 * j1 < 2 * j2 + 2 := by exact_mod_cast (by linarith : (2 * j1 : ℝ) < 2 * j2 + 2)
          have : 2 * j2 < 2 * j1 + 2 := by exact_mod_cast (by linarith : (2 * j2 : ℝ) < 2 * j1 + 2)
          omega
        subst hj
        have hi : i1 = i2 := by
          have h12 : brickX0 i1 j1 < brickX1 i2 j1 := by exact_mod_cast (by linarith : (brickX0 i1 j1 : ℝ) < brickX1 i2 j1)
          have h21 : brickX0 i2 j1 < brickX1 i1 j1 := by exact_mod_cast (by linarith : (brickX0 i2 j1 : ℝ) < brickX1 i1 j1)
          unfold brickX0 brickX1 at h12 h21
          split_ifs at h12 h21 <;> omega
        subst hi; exact hne rfl
      | triL i2 j2 hi2 =>
        obtain ⟨p2x0, _, _, _⟩ := uTile_interior_sub_x (.triL i2 j2 hi2) p h2
        have : (0 : ℝ) ≤ 2 * i2 := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * i2)
        have : (brickX1 i1 j1 : ℝ) ≤ 0 := by exact_mod_cast hb1.2.1
        linarith
      | triU i2 j2 hi2 =>
        obtain ⟨p2x0, _, _, _⟩ := uTile_interior_sub_x (.triU i2 j2 hi2) p h2
        have : (0 : ℝ) ≤ 2 * i2 := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * i2)
        have : (brickX1 i1 j1 : ℝ) ≤ 0 := by exact_mod_cast hb1.2.1
        linarith
    | triL i1 j1 hi1 =>
      obtain ⟨p1x0, p1x1, p1y0, p1d⟩ := uTile_interior_sub_x (.triL i1 j1 hi1) p h1
      cases c2 with
      | brick i2 j2 hi2 =>
        obtain ⟨_, p2x1, _, _⟩ := uTile_interior_sub_x (.brick i2 j2 hi2) p h2
        have hb2 := brick_bounds i2 j2 hi2
        have : (0 : ℝ) ≤ 2 * i1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * i1)
        have : (brickX1 i2 j2 : ℝ) ≤ 0 := by exact_mod_cast hb2.2.1
        linarith
      | triL i2 j2 hi2 =>
        obtain ⟨p2x0, p2x1, p2y0, _⟩ := uTile_interior_sub_x (.triL i2 j2 hi2) p h2
        have hi : i1 = i2 := by
          have : 2 * i1 < 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) < 2 * i2 + 2)
          have : 2 * i2 < 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) < 2 * i1 + 2)
          omega
        have hj : j1 = j2 := by
          have : 2 * j1 < 2 * j2 + 2 := by exact_mod_cast (by linarith : (2 * j1 : ℝ) < 2 * j2 + 2)
          have : 2 * j2 < 2 * j1 + 2 := by exact_mod_cast (by linarith : (2 * j2 : ℝ) < 2 * j1 + 2)
          omega
        subst hi; subst hj; exact hne rfl
      | triU i2 j2 hi2 =>
        obtain ⟨p2x0, p2x1, p2y1, p2d⟩ := uTile_interior_sub_x (.triU i2 j2 hi2) p h2
        have hi : i1 = i2 := by
          have : 2 * i1 < 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) < 2 * i2 + 2)
          have : 2 * i2 < 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) < 2 * i1 + 2)
          omega
        have hj : j1 = j2 := by
          have : 2 * j1 < 2 * j2 + 2 := by exact_mod_cast (by linarith : (2 * j1 : ℝ) < 2 * j2 + 2)
          have : 2 * j2 < 2 * j1 + 2 := by exact_mod_cast (by linarith : (2 * j2 : ℝ) < 2 * j1 + 2)
          omega
        subst hi; subst hj; linarith
    | triU i1 j1 hi1 =>
      obtain ⟨p1x0, p1x1, p1y1, p1d⟩ := uTile_interior_sub_x (.triU i1 j1 hi1) p h1
      cases c2 with
      | brick i2 j2 hi2 =>
        obtain ⟨_, p2x1, _, _⟩ := uTile_interior_sub_x (.brick i2 j2 hi2) p h2
        have hb2 := brick_bounds i2 j2 hi2
        have : (0 : ℝ) ≤ 2 * i1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * i1)
        have : (brickX1 i2 j2 : ℝ) ≤ 0 := by exact_mod_cast hb2.2.1
        linarith
      | triL i2 j2 hi2 =>
        obtain ⟨p2x0, p2x1, p2y0, p2d⟩ := uTile_interior_sub_x (.triL i2 j2 hi2) p h2
        have hi : i1 = i2 := by
          have : 2 * i1 < 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) < 2 * i2 + 2)
          have : 2 * i2 < 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) < 2 * i1 + 2)
          omega
        have hj : j1 = j2 := by
          have : 2 * j1 < 2 * j2 + 2 := by exact_mod_cast (by linarith : (2 * j1 : ℝ) < 2 * j2 + 2)
          have : 2 * j2 < 2 * j1 + 2 := by exact_mod_cast (by linarith : (2 * j2 : ℝ) < 2 * j1 + 2)
          omega
        subst hi; subst hj; linarith
      | triU i2 j2 hi2 =>
        obtain ⟨p2x0, p2x1, p2y1, _⟩ := uTile_interior_sub_x (.triU i2 j2 hi2) p h2
        have hi : i1 = i2 := by
          have : 2 * i1 < 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) < 2 * i2 + 2)
          have : 2 * i2 < 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) < 2 * i1 + 2)
          omega
        have hj : j1 = j2 := by
          have : 2 * j1 < 2 * j2 + 2 := by exact_mod_cast (by linarith : (2 * j1 : ℝ) < 2 * j2 + 2)
          have : 2 * j2 < 2 * j1 + 2 := by exact_mod_cast (by linarith : (2 * j2 : ℝ) < 2 * j1 + 2)
          omega
        subst hi; subst hj; exact hne rfl
  covers := by
    ext ⟨x, y⟩; simp only [mem_iUnion, mem_univ, iff_true]
    let j : ℤ := ⌊y / 2⌋
    have hj1 : (2 * j : ℝ) ≤ y := by have := Int.floor_le (y / 2); linarith
    have hj2 : y ≤ 2 * j + 2 := by have := Int.lt_floor_add_one (y / 2); linarith
    by_cases hx : 0 ≤ x
    · let i : ℤ := ⌊x / 2⌋
      have hi : 0 ≤ i := Int.floor_nonneg.mpr (by linarith)
      have hi1 : (2 * i : ℝ) ≤ x := by have := Int.floor_le (x / 2); linarith
      have hi2 : x ≤ 2 * i + 2 := by have := Int.lt_floor_add_one (x / 2); linarith
      by_cases hd : y - 2 * j ≤ x - 2 * i
      · exact ⟨.triL i j hi, by simp only [uTile, mem_ofPred_eq]; exact ⟨hi1, hi2, hj1, hd⟩⟩
      · exact ⟨.triU i j hi, by simp only [uTile, mem_ofPred_eq]; exact ⟨hi1, hi2, hj2, by linarith⟩⟩
    · push Not at hx
      by_cases hev : j % 2 = 0
      · let i : ℤ := ⌊x / 2⌋
        have hi : i < 0 := Int.floor_lt.mpr (by linarith)
        have hi1 : (2 * i : ℝ) ≤ x := by have := Int.floor_le (x / 2); linarith
        have hi2 : x ≤ 2 * i + 2 := by have := Int.lt_floor_add_one (x / 2); linarith
        refine ⟨.brick i j hi, ?_⟩
        rw [brick_region_eq]; simp [brickX0, brickX1, hev, rectSet]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · by_cases hs : -1 ≤ x
        · refine ⟨.brick (-1) j (by omega), ?_⟩
          rw [brick_region_eq]; simp [brickX0, brickX1, hev, rectSet]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · push Not at hs
          let i : ℤ := ⌊(x - 1) / 2⌋
          have hi : i < -1 := Int.floor_lt.mpr (by push_cast; linarith)
          have hi1 : (2 * i + 1 : ℝ) ≤ x := by have := Int.floor_le ((x - 1) / 2); linarith
          have hi2 : x ≤ 2 * i + 3 := by have := Int.lt_floor_add_one ((x - 1) / 2); linarith
          have hne : i ≠ -1 := by omega
          refine ⟨.brick i j (by omega), ?_⟩
          rw [brick_region_eq]; simp [brickX0, brickX1, hev, hne, rectSet]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  finiteWindows := fun r => by
    let B : Finset (ℤ × ℤ) := Finset.Icc (-(r : ℤ) - 2, -(r : ℤ) - 2) ((r : ℤ) + 1, (r : ℤ) + 1)
    let S1 : Finset UCell := (B.filter fun p => p.1 < 0).image (fun p => if h : p.1 < 0 then UCell.brick p.1 p.2 h else UCell.triL 0 0 (le_refl _))
    let S2 : Finset UCell := (B.filter fun p => 0 ≤ p.1).image (fun p => if h : 0 ≤ p.1 then UCell.triL p.1 p.2 h else UCell.triL 0 0 (le_refl _))
    let S3 : Finset UCell := (B.filter fun p => 0 ≤ p.1).image (fun p => if h : 0 ≤ p.1 then UCell.triU p.1 p.2 h else UCell.triL 0 0 (le_refl _))
    refine (Finset.finite_toSet (S1 ∪ S2 ∪ S3)).subset ?_
    rintro c ⟨p, hp, bw⟩
    have hbw := bw
    simp only [windowBox, Set.mem_Icc, Prod.le_def] at hbw
    change c ∈ S1 ∪ S2 ∪ S3
    cases c with
    | brick i j hi =>
      obtain ⟨hbx0, hbx1, hby0, hby1⟩ := uTile_x_bounds (.brick i j hi) p hp
      have hbr := brick_bounds i j hi
      have hmemB : (i, j) ∈ B := by
        simp only [B, Finset.mem_Icc, Prod.le_def]
        have h1 : -(r : ℤ) - 2 ≤ i := by
          have hb1 : (brickX1 i j : ℝ) ≤ 2 * i + 3 := by exact_mod_cast hbr.2.2.2
          have hb2 : -(r : ℝ) - 3 ≤ 2 * i := by linarith [hbw.1.1, hbx1, hb1]
          have hb3 : -(r : ℤ) - 3 ≤ 2 * i := by exact_mod_cast hb2
          omega
        have h2 : i ≤ (r : ℤ) + 1 := by omega
        have h3 : -(r : ℤ) - 2 ≤ j := by
          have : -(r : ℤ) - 2 ≤ 2 * j := by exact_mod_cast (by linarith [hbw.1.2, hby1] : -(r : ℝ) - 2 ≤ 2 * j)
          omega
        have h4 : j ≤ (r : ℤ) + 1 := by
          have : 2 * j ≤ (r : ℤ) := by exact_mod_cast (by linarith [hbw.2.2, hby0] : (2 * j : ℝ) ≤ r)
          omega
        exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hmemB, hi⟩, by simp [hi]⟩))
    | triL i j hi =>
      obtain ⟨hbx0, hbx1, hby0, hby1⟩ := uTile_x_bounds (.triL i j hi) p hp
      have hmemB : (i, j) ∈ B := by
        simp only [B, Finset.mem_Icc, Prod.le_def]
        have h1 : 2 * i ≤ (r : ℤ) := by exact_mod_cast (by linarith : (2 * i : ℝ) ≤ r)
        have h2 : -(r : ℤ) - 2 ≤ 2 * j := by exact_mod_cast (by linarith : -(r : ℝ) - 2 ≤ 2 * j)
        have h3 : 2 * j ≤ (r : ℤ) := by exact_mod_cast (by linarith : (2 * j : ℝ) ≤ r)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hmemB, hi⟩, by simp [hi]⟩))
    | triU i j hi =>
      obtain ⟨hbx0, hbx1, hby0, hby1⟩ := uTile_x_bounds (.triU i j hi) p hp
      have hmemB : (i, j) ∈ B := by
        simp only [B, Finset.mem_Icc, Prod.le_def]
        have h1 : 2 * i ≤ (r : ℤ) := by exact_mod_cast (by linarith : (2 * i : ℝ) ≤ r)
        have h2 : -(r : ℤ) - 2 ≤ 2 * j := by exact_mod_cast (by linarith : -(r : ℝ) - 2 ≤ 2 * j)
        have h3 : 2 * j ≤ (r : ℤ) := by exact_mod_cast (by linarith : (2 * j : ℝ) ≤ r)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hmemB, hi⟩, by simp [hi]⟩)

end BrickTriTiling

/-! ## Section 5: Adjacency, `cornerMean → 4`, `HasMean`, and separation at `k = 10000` -/

private lemma brick_adj_brick {i1 j1 i2 j2 : ℤ} {hi1 : i1 < 0} {hi2 : i2 < 0} :
    brickTriTiling.dual.Adj (.brick i1 j1 hi1) (.brick i2 j2 hi2) ↔
      (j1 = j2 ∧ (i1 = i2 + 1 ∨ i2 = i1 + 1)) ∨
      ((j1 = j2 + 1 ∨ j2 = j1 + 1) ∧ brickX0 i1 j1 < brickX1 i2 j2 ∧ brickX0 i2 j2 < brickX1 i1 j1) := by
  constructor
  · rintro ⟨hne, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hsub⟩
    have ha := hsub (left_mem_segment ℝ _ _)
    have hb := hsub (right_mem_segment ℝ _ _)
    simp only [Set.mem_inter_iff, brickTriTiling, brick_region_eq, rectSet, Set.mem_prod, Set.mem_Icc] at ha hb
    have hj : j1 - 1 ≤ j2 ∧ j2 ≤ j1 + 1 := by
      have h1 : 2 * j1 ≤ 2 * j2 + 2 := by exact_mod_cast (by linarith : (2 * j1 : ℝ) ≤ 2 * j2 + 2)
      have h2 : 2 * j2 ≤ 2 * j1 + 2 := by exact_mod_cast (by linarith : (2 * j2 : ℝ) ≤ 2 * j1 + 2)
      omega
    by_cases heqj : j1 = j2
    · left; refine ⟨heqj, ?_⟩
      subst heqj
      have h12 : brickX0 i1 j1 ≤ brickX1 i2 j1 := by exact_mod_cast (by linarith : (brickX0 i1 j1 : ℝ) ≤ brickX1 i2 j1)
      have h21 : brickX0 i2 j1 ≤ brickX1 i1 j1 := by exact_mod_cast (by linarith : (brickX0 i2 j1 : ℝ) ≤ brickX1 i1 j1)
      unfold brickX0 brickX1 at h12 h21
      by_contra hc; push Not at hc
      have : i1 = i2 := by split_ifs at h12 h21 <;> omega
      exact hne (by subst this; rfl)
    · right
      have hjd : j1 = j2 + 1 ∨ j2 = j1 + 1 := by omega
      have hay : ay = by_ := by
        rcases hjd with h | h
        · have : (j1 : ℝ) = j2 + 1 := by exact_mod_cast h
          linarith
        · have : (j2 : ℝ) = j1 + 1 := by exact_mod_cast h
          linarith
      have hax_ne : ax ≠ bx := fun e => hab (Prod.ext e hay)
      have hlt : brickX0 i1 j1 < brickX1 i2 j2 ∧ brickX0 i2 j2 < brickX1 i1 j1 := by
        have hx1 : (brickX0 i1 j1 : ℝ) < brickX1 i2 j2 := by
          rcases lt_or_gt_of_ne hax_ne with h | h <;> linarith
        have hx2 : (brickX0 i2 j2 : ℝ) < brickX1 i1 j1 := by
          rcases lt_or_gt_of_ne hax_ne with h | h <;> linarith
        exact ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩
      exact ⟨hjd, hlt⟩
  · intro h
    rcases h with ⟨rfl, hxd | hxd⟩ | ⟨hjd, hx1, hx2⟩
    · have heq : brickX0 i1 j1 = brickX1 i2 j1 := by
        unfold brickX0 brickX1; split_ifs <;> omega
      refine ⟨(by intro e; cases e; omega), ((brickX0 i1 j1 : ℝ), (2 * j1 : ℝ)),
        ((brickX0 i1 j1 : ℝ), (2 * j1 + 2 : ℝ)),
        (by intro e; have := congrArg Prod.snd e; linarith), fun p hp => ?_⟩
      obtain ⟨hp1, ⟨hp2, hp3⟩⟩ := (seg_vert_mem (by linarith)).mp hp
      have heq' : (brickX0 i1 j1 : ℝ) = brickX1 i2 j1 := by exact_mod_cast heq
      have hb1 := brick_bounds i1 j1 hi1
      have hb2 := brick_bounds i2 j1 hi2
      have h1 : (brickX0 i1 j1 : ℝ) ≤ brickX1 i1 j1 := by exact_mod_cast hb1.1.le
      have h2 : (brickX0 i2 j1 : ℝ) ≤ brickX1 i2 j1 := by exact_mod_cast hb2.1.le
      simp only [Set.mem_inter_iff, brickTriTiling, brick_region_eq, rectSet, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hp2, hp3⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨hp2, hp3⟩⟩⟩
    · have heq : brickX1 i1 j1 = brickX0 i2 j1 := by
        unfold brickX0 brickX1; split_ifs <;> omega
      refine ⟨(by intro e; cases e; omega), ((brickX1 i1 j1 : ℝ), (2 * j1 : ℝ)),
        ((brickX1 i1 j1 : ℝ), (2 * j1 + 2 : ℝ)),
        (by intro e; have := congrArg Prod.snd e; linarith), fun p hp => ?_⟩
      obtain ⟨hp1, ⟨hp2, hp3⟩⟩ := (seg_vert_mem (by linarith)).mp hp
      have heq' : (brickX1 i1 j1 : ℝ) = brickX0 i2 j1 := by exact_mod_cast heq
      have hb1 := brick_bounds i1 j1 hi1
      have hb2 := brick_bounds i2 j1 hi2
      have h1 : (brickX0 i1 j1 : ℝ) ≤ brickX1 i1 j1 := by exact_mod_cast hb1.1.le
      have h2 : (brickX0 i2 j1 : ℝ) ≤ brickX1 i2 j1 := by exact_mod_cast hb2.1.le
      simp only [Set.mem_inter_iff, brickTriTiling, brick_region_eq, rectSet, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hp2, hp3⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨hp2, hp3⟩⟩⟩
    · let a : ℝ := max (brickX0 i1 j1) (brickX0 i2 j2)
      let b : ℝ := min (brickX1 i1 j1) (brickX1 i2 j2)
      have hab : a < b := by
        dsimp [a, b]
        have b1 := brick_bounds i1 j1 hi1
        have b2 := brick_bounds i2 j2 hi2
        exact max_lt (lt_min (by exact_mod_cast b1.1) (by exact_mod_cast hx1))
          (lt_min (by exact_mod_cast hx2) (by exact_mod_cast b2.1))
      let y0 : ℝ := max (2 * j1) (2 * j2)
      have hy1 : y0 = 2 * j1 ∨ y0 = 2 * j2 := max_choice _ _
      refine ⟨(by intro e; cases e; omega), (a, y0), (b, y0),
        (by intro e; have := congrArg Prod.fst e; linarith), fun p hp => ?_⟩
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := (seg_horiz_mem hab.le).mp hp
      simp only [Set.mem_inter_iff, brickTriTiling, brick_region_eq, rectSet, Set.mem_prod, Set.mem_Icc]
      have ha1 : (brickX0 i1 j1 : ℝ) ≤ a := le_max_left _ _
      have ha2 : (brickX0 i2 j2 : ℝ) ≤ a := le_max_right _ _
      have hb1 : b ≤ brickX1 i1 j1 := min_le_left _ _
      have hb2 : b ≤ brickX1 i2 j2 := min_le_right _ _
      refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
      · rcases hjd with h | h
        · have hj' : (j1 : ℝ) = j2 + 1 := by exact_mod_cast h
          have : y0 = 2 * j1 := by dsimp [y0]; exact max_eq_left (by linarith)
          exact ⟨by linarith, by linarith⟩
        · have hj' : (j2 : ℝ) = j1 + 1 := by exact_mod_cast h
          have : y0 = 2 * j2 := by dsimp [y0]; exact max_eq_right (by linarith)
          exact ⟨by linarith, by linarith⟩
      · rcases hjd with h | h
        · have hj' : (j1 : ℝ) = j2 + 1 := by exact_mod_cast h
          have : y0 = 2 * j1 := by dsimp [y0]; exact max_eq_left (by linarith)
          exact ⟨by linarith, by linarith⟩
        · have hj' : (j2 : ℝ) = j1 + 1 := by exact_mod_cast h
          have : y0 = 2 * j2 := by dsimp [y0]; exact max_eq_right (by linarith)
          exact ⟨by linarith, by linarith⟩

private lemma brick_not_adj_tri {i1 j1 i2 j2 : ℤ} {hi1 : i1 < 0} {hi2 : 0 ≤ i2}
    (hsep : i1 ≤ -2 ∨ 1 ≤ i2) :
    ¬ brickTriTiling.dual.Adj (.brick i1 j1 hi1) (.triL i2 j2 hi2) ∧
    ¬ brickTriTiling.dual.Adj (.brick i1 j1 hi1) (.triU i2 j2 hi2) := by
  have hb := brick_bounds i1 j1 hi1
  have hdis : ∀ (p : Plane), p ∈ (uTile (.brick i1 j1 hi1)).region →
      p.1 ≤ brickX1 i1 j1 := fun p hp => (uTile_x_bounds _ p hp).2.1
  have htriL : ∀ (p : Plane), p ∈ (uTile (.triL i2 j2 hi2)).region →
      (2 * i2 : ℝ) ≤ p.1 := fun p hp => (uTile_x_bounds _ p hp).1
  have htriU : ∀ (p : Plane), p ∈ (uTile (.triU i2 j2 hi2)).region →
      (2 * i2 : ℝ) ≤ p.1 := fun p hp => (uTile_x_bounds _ p hp).1
  have hgap : (brickX1 i1 j1 : ℝ) < (2 * i2 : ℝ) := by
    have : brickX1 i1 j1 < 2 * i2 := by
      rcases hsep with h | h
      · unfold brickX1; split_ifs <;> omega
      · omega
    exact_mod_cast this
  exact ⟨fun ⟨_, a, _, _, hs⟩ => by
      have ha := hs (left_mem_segment ℝ _ _)
      linarith [hdis a ha.1, htriL a ha.2],
    fun ⟨_, a, _, _, hs⟩ => by
      have ha := hs (left_mem_segment ℝ _ _)
      linarith [hdis a ha.1, htriU a ha.2]⟩

private lemma tri_adj_triL_triL {i1 j1 i2 j2 : ℤ} {hi1 : 0 ≤ i1} {hi2 : 0 ≤ i2} :
    ¬ brickTriTiling.dual.Adj (.triL i1 j1 hi1) (.triL i2 j2 hi2) := by
  rintro ⟨hne, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩
  have ha := hs (left_mem_segment ℝ _ _)
  have hb := hs (right_mem_segment ℝ _ _)
  simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq] at ha hb
  have hx : i1 - 1 ≤ i2 ∧ i2 ≤ i1 + 1 := by
    have : 2 * i1 ≤ 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) ≤ 2 * i2 + 2)
    have : 2 * i2 ≤ 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) ≤ 2 * i1 + 2)
    omega
  have hy : j1 - 1 ≤ j2 ∧ j2 ≤ j1 + 1 := by
    have : 2 * j1 ≤ 2 * j2 + 2 := by exact_mod_cast (by linarith [ha.1.2.2.2, ha.1.2.1, ha.2.2.2.1] : (2 * j1 : ℝ) ≤ 2 * j2 + 2)
    have : 2 * j2 ≤ 2 * j1 + 2 := by exact_mod_cast (by linarith [ha.2.2.2.2, ha.2.2.1, ha.1.2.2.1] : (2 * j2 : ℝ) ≤ 2 * j1 + 2)
    omega
  have hne2 : i1 ≠ i2 ∨ j1 ≠ j2 := by
    by_contra h; push Not at h; exact hne (by rcases h with ⟨rfl, rfl⟩; rfl)
  -- For two distinct lower triangles, any shared boundary point is a single corner!
  by_cases hix : i1 = i2
  · subst hix
    have hjd : j1 = j2 + 1 ∨ j2 = j1 + 1 := by omega
    rcases hjd with rfl | rfl <;> push_cast at ha hb
    · have : (ay : ℝ) = 2 * j2 + 2 := by linarith [ha.1.2.2.1, ha.2.2.2.2, ha.2.2.1]
      have : (ax : ℝ) = 2 * i1 + 2 := by linarith [ha.1.2.2.1, ha.2.2.2.2, ha.2.2.1, ha.1.2.1]
      have : (by_ : ℝ) = 2 * j2 + 2 := by linarith [hb.1.2.2.1, hb.2.2.2.2, hb.2.2.1]
      have : (bx : ℝ) = 2 * i1 + 2 := by linarith [hb.1.2.2.1, hb.2.2.2.2, hb.2.2.1, hb.1.2.1]
      exact hab (Prod.ext (by linarith) (by linarith))
    · have : (ay : ℝ) = 2 * j1 + 2 := by linarith [ha.2.2.2.1, ha.1.2.2.2, ha.1.2.1]
      have : (ax : ℝ) = 2 * i1 + 2 := by linarith [ha.2.2.2.1, ha.1.2.2.2, ha.1.2.1, ha.2.2.1]
      have : (by_ : ℝ) = 2 * j1 + 2 := by linarith [hb.2.2.2.1, hb.1.2.2.2, hb.1.2.1]
      have : (bx : ℝ) = 2 * i1 + 2 := by linarith [hb.2.2.2.1, hb.1.2.2.2, hb.1.2.1, hb.2.2.1]
      exact hab (Prod.ext (by linarith) (by linarith))
  · have hxd : i1 = i2 + 1 ∨ i2 = i1 + 1 := by omega
    rcases hxd with rfl | rfl <;> push_cast at ha hb
    · have : (ax : ℝ) = 2 * i2 + 2 := by linarith [ha.1.1, ha.2.2.1]
      have : (bx : ℝ) = 2 * i2 + 2 := by linarith [hb.1.1, hb.2.2.1]
      have hj : j1 = j2 ∨ j1 = j2 + 1 ∨ j2 = j1 + 1 := by omega
      rcases hj with rfl | rfl | rfl <;> push_cast at ha hb <;>
        exact hab (Prod.ext (by linarith) (by linarith [ha.1.2.2.2, ha.1.2.2.1, ha.2.2.2.2, ha.2.2.2.1,
          hb.1.2.2.2, hb.1.2.2.1, hb.2.2.2.2, hb.2.2.2.1]))
    · have : (ax : ℝ) = 2 * i1 + 2 := by linarith [ha.2.1, ha.1.2.1]
      have : (bx : ℝ) = 2 * i1 + 2 := by linarith [hb.2.1, hb.1.2.1]
      have hj : j1 = j2 ∨ j1 = j2 + 1 ∨ j2 = j1 + 1 := by omega
      rcases hj with rfl | rfl | rfl <;> push_cast at ha hb <;>
        exact hab (Prod.ext (by linarith) (by linarith [ha.1.2.2.2, ha.1.2.2.1, ha.2.2.2.2, ha.2.2.2.1,
          hb.1.2.2.2, hb.1.2.2.1, hb.2.2.2.2, hb.2.2.2.1]))

private lemma tri_adj_triU_triU {i1 j1 i2 j2 : ℤ} {hi1 : 0 ≤ i1} {hi2 : 0 ≤ i2} :
    ¬ brickTriTiling.dual.Adj (.triU i1 j1 hi1) (.triU i2 j2 hi2) := by
  rintro ⟨hne, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩
  have ha := hs (left_mem_segment ℝ _ _)
  have hb := hs (right_mem_segment ℝ _ _)
  simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq] at ha hb
  have hx : i1 - 1 ≤ i2 ∧ i2 ≤ i1 + 1 := by
    have : 2 * i1 ≤ 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) ≤ 2 * i2 + 2)
    have : 2 * i2 ≤ 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) ≤ 2 * i1 + 2)
    omega
  have hy : j1 - 1 ≤ j2 ∧ j2 ≤ j1 + 1 := by
    have : 2 * j1 ≤ 2 * j2 + 2 := by exact_mod_cast (by linarith [ha.1.2.2.2, ha.1.1, ha.2.2.2.1] : (2 * j1 : ℝ) ≤ 2 * j2 + 2)
    have : 2 * j2 ≤ 2 * j1 + 2 := by exact_mod_cast (by linarith [ha.2.2.2.2, ha.2.1, ha.1.2.2.1] : (2 * j2 : ℝ) ≤ 2 * j1 + 2)
    omega
  have hne2 : i1 ≠ i2 ∨ j1 ≠ j2 := by
    by_contra h; push Not at h; exact hne (by rcases h with ⟨rfl, rfl⟩; rfl)
  have hcases : (i1 = i2 ∧ (j1 = j2 + 1 ∨ j2 = j1 + 1)) ∨
      ((i1 = i2 + 1 ∨ i2 = i1 + 1) ∧ (j1 = j2 ∨ j1 = j2 + 1 ∨ j2 = j1 + 1)) := by omega
  rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
    push_cast at ha hb <;>
    exact hab (Prod.ext (by linarith) (by linarith))

private lemma triL_adj_triU_iff {i1 j1 i2 j2 : ℤ} {hi1 : 0 ≤ i1} {hi2 : 0 ≤ i2} :
    brickTriTiling.dual.Adj (.triL i1 j1 hi1) (.triU i2 j2 hi2) ↔
      (i1 = i2 ∧ j1 = j2) ∨ (i1 = i2 ∧ j1 = j2 + 1) ∨ (i2 = i1 + 1 ∧ j1 = j2) := by
  constructor
  · rintro ⟨_, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩
    have ha := hs (left_mem_segment ℝ _ _)
    have hb := hs (right_mem_segment ℝ _ _)
    simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq] at ha hb
    have hx : i1 - 1 ≤ i2 ∧ i2 ≤ i1 + 1 := by
      have : 2 * i1 ≤ 2 * i2 + 2 := by exact_mod_cast (by linarith : (2 * i1 : ℝ) ≤ 2 * i2 + 2)
      have : 2 * i2 ≤ 2 * i1 + 2 := by exact_mod_cast (by linarith : (2 * i2 : ℝ) ≤ 2 * i1 + 2)
      omega
    have hy : j1 - 1 ≤ j2 ∧ j2 ≤ j1 + 1 := by
      have : 2 * j1 ≤ 2 * j2 + 2 := by exact_mod_cast (by linarith [ha.1.2.2.1, ha.2.2.2.1] : (2 * j1 : ℝ) ≤ 2 * j2 + 2)
      have : 2 * j2 ≤ 2 * j1 + 2 := by exact_mod_cast (by linarith [ha.2.2.2.2, ha.2.1, ha.1.2.2.2, ha.1.2.1] : (2 * j2 : ℝ) ≤ 2 * j1 + 2)
      omega
    by_contra hc; push Not at hc
    have hrem : (i1 = i2 ∧ j2 = j1 + 1) ∨ (i1 = i2 + 1 ∧ (j1 = j2 ∨ j1 = j2 + 1 ∨ j2 = j1 + 1)) ∨
        (i2 = i1 + 1 ∧ (j1 = j2 + 1 ∨ j2 = j1 + 1)) := by omega
    rcases hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      push_cast at ha hb <;>
      exact hab (Prod.ext (by linarith) (by linarith))
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(by intro e; cases e), ((2 * i1 : ℝ), (2 * j1 : ℝ)), ((2 * i1 + 2 : ℝ), (2 * j1 + 2 : ℝ)),
        (by intro e; have := congrArg Prod.fst e; linarith), fun p hp => ?_⟩
      rw [mem_segment_iff] at hp; obtain ⟨t, s, ht, hs, hts, rfl⟩ := hp
      simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 : t * (2 * (i1 : ℝ)) + s * (2 * i1 + 2) = 2 * i1 + 2 * s := by
        have : (t + s) * (2 * (i1 : ℝ)) = 2 * i1 := by rw [hts, one_mul]
        linarith
      have h2 : t * (2 * (j1 : ℝ)) + s * (2 * j1 + 2) = 2 * j1 + 2 * s := by
        have : (t + s) * (2 * (j1 : ℝ)) = 2 * j1 := by rw [hts, one_mul]
        linarith
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
             ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · refine ⟨(by intro e; cases e), ((2 * i1 : ℝ), (2 * j2 + 2 : ℝ)), ((2 * i1 + 2 : ℝ), (2 * j2 + 2 : ℝ)),
        (by intro e; have := congrArg Prod.fst e; linarith), fun p hp => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (seg_horiz_mem (by linarith)).mp hp
      simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq]; push_cast
      exact ⟨⟨h1, h2, by linarith, by linarith⟩, ⟨h1, h2, by linarith, by linarith⟩⟩
    · refine ⟨(by intro e; cases e), ((2 * i1 + 2 : ℝ), (2 * j1 : ℝ)), ((2 * i1 + 2 : ℝ), (2 * j1 + 2 : ℝ)),
        (by intro e; have := congrArg Prod.snd e; linarith), fun p hp => ?_⟩
      obtain ⟨h1, ⟨h2, h3⟩⟩ := (seg_vert_mem (by linarith)).mp hp
      simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq]; push_cast
      exact ⟨⟨by linarith, by linarith, h2, by linarith⟩, ⟨by linarith, by linarith, h3, by linarith⟩⟩

private lemma uTile_deg_le (r : ℕ) (v : ↥(brickTriTiling.window r)) :
    ((brickTriTiling.patch r).neighborFinset v).card ≤ 6 := by
  cases hv : v.1 with
  | brick i j hi =>
    by_cases hseam : i = -1
    · let f : Fin 6 → UCell := fun k => match k with
        | 0 => .brick (i - 1) j (by omega)
        | 1 => .brick (i - 1) (j + 1) (by omega)
        | 2 => .brick i (j + 1) hi
        | 3 => .brick (i - 1) (j - 1) (by omega)
        | 4 => .brick i (j - 1) hi
        | 5 => .triU 0 j (le_refl _)
      refine (Finset.card_le_card_of_injOn (t := Finset.univ.image f) Subtype.val ?_
        (fun _ _ _ _ h => Subtype.ext h)).trans (Finset.card_image_le.trans (by simp))
      intro w hw
      have ha : brickTriTiling.dual.Adj (.brick i j hi) w.1 := by
        rw [← hv]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v w).mp hw
      refine Finset.mem_image.mpr ?_
      cases hwv : w.1 with
      | brick i2 j2 hi2 =>
        rw [hwv] at ha; have h := brick_adj_brick.mp ha
        rcases h with ⟨rfl, h1 | h1⟩ | ⟨hjd, hx1, hx2⟩
        · exact ⟨0, Finset.mem_univ _, by dsimp [f]; congr 1; omega⟩
        · omega
        · unfold brickX0 brickX1 at hx1 hx2
          have : (i2 = i ∨ i2 = i - 1) ∧ (j2 = j + 1 ∨ j2 = j - 1) := by
            subst hseam; split_ifs at hx1 hx2 <;> omega
          rcases this with ⟨rfl | rfl, rfl | rfl⟩
          · exact ⟨2, Finset.mem_univ _, rfl⟩
          · exact ⟨4, Finset.mem_univ _, rfl⟩
          · exact ⟨1, Finset.mem_univ _, rfl⟩
          · exact ⟨3, Finset.mem_univ _, rfl⟩
      | triL i2 j2 hi2 =>
        rw [hwv] at ha; exfalso
        by_cases h0 : i2 = 0
        · subst h0; obtain ⟨_, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩ := ha
          have ha' := hs (left_mem_segment ℝ _ _)
          have hb' := hs (right_mem_segment ℝ _ _)
          obtain ⟨b1x0, b1x1, b1y0, b1y1⟩ := uTile_x_bounds (.brick i j hi) _ ha'.1
          obtain ⟨b2x0, b2x1, b2y0, b2y1⟩ := uTile_x_bounds (.brick i j hi) _ hb'.1
          dsimp only at b1x0 b1x1 b1y0 b1y1 b2x0 b2x1 b2y0 b2y1
          have hbr := brick_bounds i j hi
          simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq, Int.cast_zero, mul_zero,
            zero_add, sub_zero] at ha' hb'
          have hbx1 : (brickX1 i j : ℝ) ≤ 0 := by exact_mod_cast hbr.2.1
          have hax : ax = 0 := by linarith [b1x1, ha'.2.1, hbx1]
          have hbx : bx = 0 := by linarith [b2x1, hb'.2.1, hbx1]
          have hay : ay = 2 * j2 := by linarith [ha'.2.2.2.1, ha'.2.2.2.2, hax]
          have hby : by_ = 2 * j2 := by linarith [hb'.2.2.2.1, hb'.2.2.2.2, hbx]
          exact hab (Prod.ext (by linarith) (by linarith))
        · exact (brick_not_adj_tri (i1 := i) (j1 := j) (i2 := i2) (j2 := j2) (Or.inr (by omega))).1 ha
      | triU i2 j2 hi2 =>
        rw [hwv] at ha
        by_cases h0 : i2 = 0
        · subst h0
          have hjj : j2 = j := by
            obtain ⟨_, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩ := ha
            have ha' := hs (left_mem_segment ℝ _ _)
            have hb' := hs (right_mem_segment ℝ _ _)
            obtain ⟨b1x0, b1x1, b1y0, b1y1⟩ := uTile_x_bounds (.brick i j hi) _ ha'.1
            obtain ⟨b2x0, b2x1, b2y0, b2y1⟩ := uTile_x_bounds (.brick i j hi) _ hb'.1
            obtain ⟨c1x0, c1x1, c1y0, c1y1⟩ := uTile_x_bounds (.triU 0 j2 hi2) _ ha'.2
            obtain ⟨c2x0, c2x1, c2y0, c2y1⟩ := uTile_x_bounds (.triU 0 j2 hi2) _ hb'.2
            dsimp only at b1x0 b1x1 b1y0 b1y1 b2x0 b2x1 b2y0 b2y1 c1x0 c1x1 c1y0 c1y1 c2x0 c2x1 c2y0 c2y1
            simp only [Int.cast_zero, mul_zero] at c1x0 c2x0
            have hbr := brick_bounds i j hi
            have hbx1 : (brickX1 i j : ℝ) ≤ 0 := by exact_mod_cast hbr.2.1
            have hax : ax = 0 := by linarith [b1x1, c1x0, hbx1]
            have hbx : bx = 0 := by linarith [b2x1, c2x0, hbx1]
            have hj12 : j - 1 ≤ j2 ∧ j2 ≤ j + 1 := by
              have : 2 * j ≤ 2 * j2 + 2 := by exact_mod_cast (by linarith [b1y0, c1y1] : (2 * j : ℝ) ≤ 2 * j2 + 2)
              have : 2 * j2 ≤ 2 * j + 2 := by exact_mod_cast (by linarith [c1y0, b1y1] : (2 * j2 : ℝ) ≤ 2 * j + 2)
              omega
            by_contra hne
            have : j = j2 + 1 ∨ j2 = j + 1 := by omega
            rcases this with rfl | rfl <;> push_cast at b1y0 b1y1 b2y0 b2y1 c1y0 c1y1 c2y0 c2y1 <;>
              exact hab (Prod.ext (by linarith) (by linarith))
          subst hjj; exact ⟨5, Finset.mem_univ _, rfl⟩
        · exfalso; exact (brick_not_adj_tri (Or.inr (by omega))).2 ha
    · let off : ℤ := if j % 2 = 0 then -1 else 0
      let f : Fin 6 → UCell := fun k => match k with
        | 0 => .brick (i - 1) j (by omega)
        | 1 => .brick (i + 1) j (by omega)
        | 2 => .brick (i + off) (j + 1) (by dsimp [off]; split_ifs <;> omega)
        | 3 => .brick (i + off + 1) (j + 1) (by dsimp [off]; split_ifs <;> omega)
        | 4 => .brick (i + off) (j - 1) (by dsimp [off]; split_ifs <;> omega)
        | 5 => .brick (i + off + 1) (j - 1) (by dsimp [off]; split_ifs <;> omega)
      refine (Finset.card_le_card_of_injOn (t := Finset.univ.image f) Subtype.val ?_
        (fun _ _ _ _ h => Subtype.ext h)).trans (Finset.card_image_le.trans (by simp))
      intro w hw
      have ha : brickTriTiling.dual.Adj (.brick i j hi) w.1 := by
        rw [← hv]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v w).mp hw
      refine Finset.mem_image.mpr ?_
      cases hwv : w.1 with
      | triL _ _ _ => rw [hwv] at ha; exact absurd ha (brick_not_adj_tri (Or.inl (by omega))).1
      | triU _ _ _ => rw [hwv] at ha; exact absurd ha (brick_not_adj_tri (Or.inl (by omega))).2
      | brick i2 j2 hi2 =>
        rw [hwv] at ha; have h := brick_adj_brick.mp ha
        rcases h with ⟨rfl, h1 | h1⟩ | ⟨hjd, hx1, hx2⟩
        · exact ⟨0, Finset.mem_univ _, by dsimp [f]; congr 1; omega⟩
        · exact ⟨1, Finset.mem_univ _, by dsimp [f]; congr 1; omega⟩
        · unfold brickX0 brickX1 at hx1 hx2
          have hi2c : i2 = i + off ∨ i2 = i + off + 1 := by
            dsimp [off]; split_ifs at hx1 hx2 ⊢ <;> omega
          rcases hjd with hjd | hjd <;> rcases hi2c with hi2c | hi2c
          · exact ⟨4, Finset.mem_univ _, by dsimp [f]; congr 1 <;> omega⟩
          · exact ⟨5, Finset.mem_univ _, by dsimp [f]; congr 1 <;> omega⟩
          · exact ⟨2, Finset.mem_univ _, by dsimp [f]; congr 1 <;> omega⟩
          · exact ⟨3, Finset.mem_univ _, by dsimp [f]; congr 1 <;> omega⟩
  | triL i j hi =>
    let f : Fin 3 → UCell := fun k => match k with
      | 0 => .triU i j hi
      | 1 => .triU i (j - 1) hi
      | 2 => .triU (i + 1) j (by omega)
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.image f) Subtype.val ?_
      (fun _ _ _ _ h => Subtype.ext h)).trans (Finset.card_image_le.trans (by simp))
    intro w hw
    have ha : brickTriTiling.dual.Adj (.triL i j hi) w.1 := by
      rw [← hv]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v w).mp hw
    refine Finset.mem_image.mpr ?_
    cases hwv : w.1 with
    | triL _ _ _ => rw [hwv] at ha; exact absurd ha tri_adj_triL_triL
    | triU i2 j2 hi2 =>
      rw [hwv] at ha
      rcases triL_adj_triU_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, by dsimp [f]; congr 1; omega⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
    | brick i2 j2 hi2 =>
      rw [hwv] at ha; exfalso
      have hsym := ha.symm
      by_cases h1 : 1 ≤ i
      · exact (brick_not_adj_tri (Or.inr h1)).1 hsym
      · have hi0 : i = 0 := by omega
        subst hi0
        obtain ⟨_, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩ := hsym
        have ha' := hs (left_mem_segment ℝ _ _)
        have hb' := hs (right_mem_segment ℝ _ _)
        have hbr := brick_bounds i2 j2 hi2
        have hbx1 : (brickX1 i2 j2 : ℝ) ≤ 0 := by exact_mod_cast hbr.2.1
        obtain ⟨b1x0, b1x1, b1y0, b1y1⟩ := uTile_x_bounds (.brick i2 j2 hi2) _ ha'.1
        obtain ⟨b2x0, b2x1, b2y0, b2y1⟩ := uTile_x_bounds (.brick i2 j2 hi2) _ hb'.1
        dsimp only at b1x0 b1x1 b1y0 b1y1 b2x0 b2x1 b2y0 b2y1
        simp only [Set.mem_inter_iff, brickTriTiling, uTile, mem_ofPred_eq, Int.cast_zero, mul_zero,
          zero_add, sub_zero] at ha' hb'
        exact hab (Prod.ext (by linarith [b1x1, b2x1, ha'.2.1, hb'.2.1, hbx1])
          (by linarith [ha'.2.2.2.1, ha'.2.2.2.2, hb'.2.2.2.1, hb'.2.2.2.2, b1x1, b2x1, ha'.2.1, hb'.2.1, hbx1]))
  | triU i j hi =>
    let f : Fin 3 → UCell := fun k => match k with
      | 0 => .triL i j hi
      | 1 => .triL i (j + 1) hi
      | 2 => if h : 1 ≤ i then .triL (i - 1) j (by omega) else .brick (-1) j (by omega)
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.image f) Subtype.val ?_
      (fun _ _ _ _ h => Subtype.ext h)).trans (Finset.card_image_le.trans (by simp))
    intro w hw
    have ha : brickTriTiling.dual.Adj (.triU i j hi) w.1 := by
      rw [← hv]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v w).mp hw
    refine Finset.mem_image.mpr ?_
    cases hwv : w.1 with
    | triU _ _ _ => rw [hwv] at ha; exact absurd ha tri_adj_triU_triU
    | triL i2 j2 hi2 =>
      rw [hwv] at ha
      rcases triL_adj_triU_iff.mp ha.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, by simp [f, hwv]⟩
      · exact ⟨2, Finset.mem_univ _, by dsimp [f]; rw [dif_pos (by omega : 1 ≤ i2 + 1)]; congr 1; omega⟩
    | brick i2 j2 hi2 =>
      rw [hwv] at ha
      have hsym := ha.symm
      by_cases h1 : 1 ≤ i
      · exact absurd hsym (brick_not_adj_tri (Or.inr h1)).2
      · have hi0 : i = 0 := by omega
        subst hi0
        obtain ⟨_, ⟨ax, ay⟩, ⟨bx, by_⟩, hab, hs⟩ := hsym
        have ha' := hs (left_mem_segment ℝ _ _)
        have hb' := hs (right_mem_segment ℝ _ _)
        obtain ⟨b1x0, b1x1, b1y0, b1y1⟩ := uTile_x_bounds (.brick i2 j2 hi2) _ ha'.1
        obtain ⟨b2x0, b2x1, b2y0, b2y1⟩ := uTile_x_bounds (.brick i2 j2 hi2) _ hb'.1
        obtain ⟨c1x0, c1x1, c1y0, c1y1⟩ := uTile_x_bounds (.triU 0 j hi) _ ha'.2
        obtain ⟨c2x0, c2x1, c2y0, c2y1⟩ := uTile_x_bounds (.triU 0 j hi) _ hb'.2
        dsimp only at b1x0 b1x1 b1y0 b1y1 b2x0 b2x1 b2y0 b2y1 c1x0 c1x1 c1y0 c1y1 c2x0 c2x1 c2y0 c2y1
        simp only [Int.cast_zero, mul_zero] at c1x0 c2x0
        have hbr := brick_bounds i2 j2 hi2
        have hbx1 : (brickX1 i2 j2 : ℝ) ≤ 0 := by exact_mod_cast hbr.2.1
        have hax : ax = 0 := by linarith [b1x1, c1x0, hbx1]
        have hbx : bx = 0 := by linarith [b2x1, c2x0, hbx1]
        have hi2e : i2 = -1 := by
          have hx1 : (brickX1 i2 j2 : ℝ) = 0 := by linarith [b1x1, c1x0, hbx1]
          have : brickX1 i2 j2 = 0 := by exact_mod_cast hx1
          unfold brickX1 at this; split_ifs at this <;> omega
        have hj2e : j2 = j := by
          have hj12 : j - 1 ≤ j2 ∧ j2 ≤ j + 1 := by
            have : 2 * j ≤ 2 * j2 + 2 := by exact_mod_cast (by linarith [c1y0, b1y1] : (2 * j : ℝ) ≤ 2 * j2 + 2)
            have : 2 * j2 ≤ 2 * j + 2 := by exact_mod_cast (by linarith [b1y0, c1y1] : (2 * j2 : ℝ) ≤ 2 * j + 2)
            omega
          by_contra hne
          have : j = j2 + 1 ∨ j2 = j + 1 := by omega
          rcases this with rfl | rfl <;> push_cast at b1y0 b1y1 b2y0 b2y1 c1y0 c1y1 c2y0 c2y1 <;>
            exact hab (Prod.ext (by linarith) (by linarith))
        subst hi2e; subst hj2e
        exact ⟨2, Finset.mem_univ _, by dsimp [f]⟩

/-! ## Section 6: Bulk params, `cornerMean → 4`, `HasMean` via `⨆ R`, and `OMA.solution` -/

/-- Exact bulk params for an interior brick (`i ≤ -4`) in `brickTriTiling.patch r`. -/
private lemma brick_mem_window (r : ℕ) (i j : ℤ) (hi : i < 0)
    (h1 : -(r : ℤ) ≤ 2 * i) (h2 : 2 * i ≤ -2) (h3 : -(r : ℤ) ≤ 2 * j) (h4 : 2 * j + 2 ≤ r) :
    UCell.brick i j hi ∈ brickTriTiling.window r := by
  refine (Set.Finite.mem_toFinset (brickTriTiling.finiteWindows r)).mpr ?_
  have hbr := brick_bounds i j hi
  refine ⟨((brickX0 i j : ℝ), (2 * j : ℝ)), ?_, ?_⟩
  · rw [show (brickTriTiling.tile (UCell.brick i j hi)).region = rectSet (brickX0 i j) (brickX1 i j) (2 * j) (2 * j + 2) from
      brick_region_eq i j hi]
    exact ⟨⟨le_rfl, by dsimp; exact_mod_cast hbr.1.le⟩, ⟨le_rfl, by dsimp; linarith⟩⟩
  · exact ⟨⟨by dsimp; exact_mod_cast (by omega : -(r : ℤ) ≤ brickX0 i j), by dsimp; exact_mod_cast h3⟩,
           ⟨by dsimp; exact_mod_cast (by omega : brickX0 i j ≤ r), by dsimp; exact_mod_cast (by omega : 2 * j ≤ r)⟩⟩

private lemma tri_mem_window (r : ℕ) (i j : ℤ) (hi : 0 ≤ i) (upper : Bool)
    (h1 : 2 * i + 2 ≤ r) (h2 : -(r : ℤ) ≤ 2 * j) (h3 : 2 * j + 2 ≤ r) :
    (if upper then UCell.triU i j hi else UCell.triL i j hi) ∈ brickTriTiling.window r := by
  refine (Set.Finite.mem_toFinset (brickTriTiling.finiteWindows r)).mpr ?_
  cases upper
  · refine ⟨((2 * i : ℝ), (2 * j : ℝ)), ?_, ?_⟩
    · simp [brickTriTiling, uTile]
    · exact ⟨⟨by dsimp; exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * i), by dsimp; exact_mod_cast h2⟩,
             ⟨by dsimp; exact_mod_cast (by omega : 2 * i ≤ r), by dsimp; exact_mod_cast (by omega : 2 * j ≤ r)⟩⟩
  · refine ⟨((2 * i : ℝ), (2 * j : ℝ)), ?_, ?_⟩
    · simp [brickTriTiling, uTile]
    · exact ⟨⟨by dsimp; exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * i), by dsimp; exact_mod_cast h2⟩,
             ⟨by dsimp; exact_mod_cast (by omega : 2 * i ≤ r), by dsimp; exact_mod_cast (by omega : 2 * j ≤ r)⟩⟩

private def cellCoord : UCell → ℤ × ℤ × ℤ
  | .brick i j _ => (0, i, j)
  | .triL i j _ => (1, i, j)
  | .triU i j _ => (2, i, j)

private def brickRel (i j a b : ℤ) : Prop :=
  (b = j ∧ (a = i - 1 ∨ a = i + 1)) ∨
  ((b = j - 1 ∨ b = j + 1) ∧ brickX0 i j < brickX1 a b ∧ brickX0 a b < brickX1 i j)

private lemma brickRel_mem_iff {i j a b : ℤ} (hi : i ≤ -2) (ha : a ≤ -1) :
    brickRel i j a b ↔
      let off : ℤ := if j % 2 = 0 then -1 else 0
      (a, b) = (i - 1, j) ∨ (a, b) = (i + 1, j) ∨
      (a, b) = (i + off, j + 1) ∨ (a, b) = (i + off + 1, j + 1) ∨
      (a, b) = (i + off, j - 1) ∨ (a, b) = (i + off + 1, j - 1) := by
  unfold brickRel brickX0 brickX1
  dsimp only
  have hbm1 : (j - 1) % 2 = 0 ↔ j % 2 ≠ 0 := by omega
  have hbp1 : (j + 1) % 2 = 0 ↔ j % 2 ≠ 0 := by omega
  by_cases hj : j % 2 = 0
  · simp only [hj, ↓reduceIte, hbm1, hbp1, not_true_eq_false, Prod.mk.injEq]
    by_cases ham1 : a = -1 <;> simp only [ham1, ↓reduceIte] <;> omega
  · simp only [hj, ↓reduceIte, hbm1, hbp1, ne_eq, not_false_eq_true, Prod.mk.injEq]
    by_cases ham1 : a = -1 <;> simp only [ham1, ↓reduceIte] <;> omega

private lemma brick_adj_iff_rel {i j a b : ℤ} {hi : i < 0} {ha : a < 0} :
    brickTriTiling.dual.Adj (.brick i j hi) (.brick a b ha) ↔ brickRel i j a b := by
  rw [brick_adj_brick]; unfold brickRel; omega

private lemma brickRel_common_pair {i j a b : ℤ} (hi : i ≤ -4)
    (hab : brickRel i j a b) :
    ∃ c1 c2 : ℤ × ℤ, c1 ≠ c2 ∧
      (∀ w : ℤ × ℤ, (brickRel i j w.1 w.2 ∧ brickRel a b w.1 w.2) ↔ w = c1 ∨ w = c2) := by
  have ha_le : a ≤ -3 := by unfold brickRel brickX0 brickX1 at hab; split_ifs at hab <;> omega
  have hrel_i : ∀ w : ℤ × ℤ, brickRel i j w.1 w.2 → w.1 ≤ -2 := by
    intro w hw; unfold brickRel brickX0 brickX1 at hw; split_ifs at hw <;> omega
  have hmk : ∀ (c1 c2 : ℤ × ℤ), c1.1 ≤ -2 → c2.1 ≤ -2 → (c1.1 ≠ c2.1 ∨ c1.2 ≠ c2.2) →
      (∀ x y : ℤ, x ≤ -2 →
        ((brickRel i j x y ∧ brickRel a b x y) ↔
          (x = c1.1 ∧ y = c1.2) ∨ (x = c2.1 ∧ y = c2.2))) →
      ∃ p q : ℤ × ℤ, p ≠ q ∧
        (∀ w : ℤ × ℤ, (brickRel i j w.1 w.2 ∧ brickRel a b w.1 w.2) ↔ w = p ∨ w = q) := by
    intro c1 c2 hc1 hc2 hne hiff
    refine ⟨c1, c2, fun e => by rcases hne with h | h; exact h (congrArg Prod.fst e); exact h (congrArg Prod.snd e), ?_⟩
    rintro ⟨x, y⟩; constructor
    · intro hh
      rcases (hiff x y (hrel_i (x, y) hh.1)).mp hh with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; exact Prod.ext hx hy
      · right; exact Prod.ext hx hy
    · rintro (h | h)
      · rw [h]; exact (hiff c1.1 c1.2 hc1).mpr (Or.inl ⟨rfl, rfl⟩)
      · rw [h]; exact (hiff c2.1 c2.2 hc2).mpr (Or.inr ⟨rfl, rfl⟩)
  have hcases := (brickRel_mem_iff (by omega) (by omega)).mp hab
  by_cases hj : j % 2 = 0
  · dsimp only at hcases; simp only [hj, ↓reduceIte, Prod.mk.injEq] at hcases
    have hi_iff : ∀ x y : ℤ, x ≤ -2 → (brickRel i j x y ↔
        (x = i - 1 ∧ y = j) ∨ (x = i + 1 ∧ y = j) ∨
        (x = i - 1 ∧ y = j + 1) ∨ (x = i ∧ y = j + 1) ∨
        (x = i - 1 ∧ y = j - 1) ∨ (x = i ∧ y = j - 1)) := fun x y hx => by
      have := brickRel_mem_iff (i := i) (j := j) (a := x) (b := y) (by omega) (by omega)
      dsimp only at this; simp only [hj, ↓reduceIte, Prod.mk.injEq] at this; convert this using 1; omega
    rcases hcases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · refine hmk (i - 1, j + 1) (i - 1, j - 1) (by omega) (by omega) (Or.inr (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hj, ↓reduceIte, Prod.mk.injEq]; omega
    · refine hmk (i, j + 1) (i, j - 1) (by omega) (by omega) (Or.inr (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hj, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j + 1) % 2 ≠ 0 := by omega
      refine hmk (i - 1, j) (i, j + 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j + 1) % 2 ≠ 0 := by omega
      refine hmk (i + 1, j) (i - 1, j + 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j - 1) % 2 ≠ 0 := by omega
      refine hmk (i - 1, j) (i, j - 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j - 1) % 2 ≠ 0 := by omega
      refine hmk (i + 1, j) (i - 1, j - 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
  · dsimp only at hcases; simp only [hj, ↓reduceIte, Prod.mk.injEq] at hcases
    have hi_iff : ∀ x y : ℤ, x ≤ -2 → (brickRel i j x y ↔
        (x = i - 1 ∧ y = j) ∨ (x = i + 1 ∧ y = j) ∨
        (x = i ∧ y = j + 1) ∨ (x = i + 1 ∧ y = j + 1) ∨
        (x = i ∧ y = j - 1) ∨ (x = i + 1 ∧ y = j - 1)) := fun x y hx => by
      have := brickRel_mem_iff (i := i) (j := j) (a := x) (b := y) (by omega) (by omega)
      dsimp only at this; simp only [hj, ↓reduceIte, Prod.mk.injEq] at this; convert this using 1; omega
    rcases hcases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · refine hmk (i, j + 1) (i, j - 1) (by omega) (by omega) (Or.inr (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hj, ↓reduceIte, Prod.mk.injEq]; omega
    · refine hmk (i + 1, j + 1) (i + 1, j - 1) (by omega) (by omega) (Or.inr (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hj, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j + 1) % 2 = 0 := by omega
      refine hmk (i - 1, j) (i + 1, j + 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j + 1) % 2 = 0 := by omega
      refine hmk (i + 1, j) (i, j + 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j - 1) % 2 = 0 := by omega
      refine hmk (i - 1, j) (i + 1, j - 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega
    · have hjb : (j - 1) % 2 = 0 := by omega
      refine hmk (i + 1, j) (i, j - 1) (by omega) (by omega) (Or.inl (by omega)) fun x y hx => ?_
      rw [hi_iff x y hx, brickRel_mem_iff (by omega) (by omega)]
      dsimp only; simp only [ha1, hb1, hjb, ↓reduceIte, Prod.mk.injEq]; omega

private lemma brickTriTiling_bulk_brick_deg (r : ℕ) (a b : ℤ) (ha : a < 0)
    (a1 : -(r : ℤ) + 2 ≤ 2 * a) (a2 : a ≤ -2) (b1 : -(r : ℤ) + 2 ≤ 2 * b) (b2 : 2 * b + 4 ≤ r)
    (u : ↥(brickTriTiling.window r)) (hu : u.1 = .brick a b ha) :
    ((brickTriTiling.patch r).neighborFinset u).card = 6 := by
  let off : ℤ := if b % 2 = 0 then -1 else 0
  have hoff : off = -1 ∨ off = 0 := by dsimp [off]; split_ifs <;> omega
  let f : Fin 6 → ↥(brickTriTiling.window r) := fun k => match k with
    | 0 => ⟨.brick (a - 1) b (by omega), brick_mem_window r (a - 1) b (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    | 1 => ⟨.brick (a + 1) b (by omega), brick_mem_window r (a + 1) b (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    | 2 => ⟨.brick (a + off) (b + 1) (by omega), brick_mem_window r (a + off) (b + 1) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    | 3 => ⟨.brick (a + off + 1) (b + 1) (by omega), brick_mem_window r (a + off + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    | 4 => ⟨.brick (a + off) (b - 1) (by omega), brick_mem_window r (a + off) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    | 5 => ⟨.brick (a + off + 1) (b - 1) (by omega), brick_mem_window r (a + off + 1) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hc := congrArg (fun z : ↥(brickTriTiling.window r) => cellCoord z.1) hxy
    fin_cases x <;> fin_cases y <;> simp only [f, cellCoord, Prod.mk.injEq] at hc <;> first | rfl | omega
  have hset : (brickTriTiling.patch r).neighborFinset u = Finset.univ.image f := by
    apply Finset.ext; intro w
    constructor
    · intro hw
      have hadj : brickTriTiling.dual.Adj (.brick a b ha) w.1 := by
        rw [← hu]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) u w).mp hw
      refine Finset.mem_image.mpr ?_
      cases hwv : w.1 with
      | triL _ _ _ => rw [hwv] at hadj; exact absurd hadj (brick_not_adj_tri (Or.inl a2)).1
      | triU _ _ _ => rw [hwv] at hadj; exact absurd hadj (brick_not_adj_tri (Or.inl a2)).2
      | brick c d hc =>
        rw [hwv] at hadj
        have hm := (brickRel_mem_iff a2 (by omega)).mp (brick_adj_iff_rel.mp hadj)
        dsimp only at hm
        rcases hm with h | h | h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact ⟨0, Finset.mem_univ _, Subtype.ext (by rw [hwv])⟩
        · exact ⟨1, Finset.mem_univ _, Subtype.ext (by rw [hwv])⟩
        · exact ⟨2, Finset.mem_univ _, Subtype.ext (by rw [hwv])⟩
        · exact ⟨3, Finset.mem_univ _, Subtype.ext (by rw [hwv])⟩
        · exact ⟨4, Finset.mem_univ _, Subtype.ext (by rw [hwv])⟩
        · exact ⟨5, Finset.mem_univ _, Subtype.ext (by rw [hwv])⟩
    · intro hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      refine (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) u (f k)).mpr ?_
      change brickTriTiling.dual.Adj u.1 (f k).1
      rw [hu]
      fin_cases k <;> exact brick_adj_iff_rel.mpr ((brickRel_mem_iff a2 (by omega)).mpr (by simp [off]))
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma brickTriTiling_bulk_brick_params (r : ℕ) (i j : ℤ) (hi : i < 0)
    (h1 : -(r : ℤ) + 6 ≤ 2 * i) (h2 : i ≤ -4)
    (h3 : -(r : ℤ) + 6 ≤ 2 * j) (h4 : 2 * j + 8 ≤ r) :
    let v : ↥(brickTriTiling.window r) := ⟨.brick i j hi, brick_mem_window r i j hi (by omega) (by omega) (by omega) (by omega)⟩
    ((brickTriTiling.patch r).neighborFinset v).card = 6 ∧
    p2Count (brickTriTiling.patch r) v = 18 := by
  intro v
  have hd_v : ((brickTriTiling.patch r).neighborFinset v).card = 6 :=
    brickTriTiling_bulk_brick_deg r i j hi (by omega) (by omega) (by omega) (by omega) v rfl
  refine ⟨hd_v, ?_⟩
  rw [p2Count_eq_nbr_sum]
  have hterm : ∀ u ∈ (brickTriTiling.patch r).neighborFinset v,
      (((brickTriTiling.patch r).neighborFinset u).card - 1 -
        ((brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u).card) = 3 := by
    intro u hu
    have hadj_vu : brickTriTiling.dual.Adj (.brick i j hi) u.1 :=
      (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v u).mp hu
    cases huv : u.1 with
    | triL _ _ _ => rw [huv] at hadj_vu; exact absurd hadj_vu (brick_not_adj_tri (Or.inl (by omega))).1
    | triU _ _ _ => rw [huv] at hadj_vu; exact absurd hadj_vu (brick_not_adj_tri (Or.inl (by omega))).2
    | brick a b ha =>
      rw [huv] at hadj_vu
      have hrel : brickRel i j a b := brick_adj_iff_rel.mp hadj_vu
      have hbox : -(r : ℤ) + 2 ≤ 2 * a ∧ a ≤ -2 ∧ -(r : ℤ) + 2 ≤ 2 * b ∧ 2 * b + 4 ≤ r := by
        unfold brickRel brickX0 brickX1 at hrel; split_ifs at hrel <;> omega
      have hdu : ((brickTriTiling.patch r).neighborFinset u).card = 6 :=
        brickTriTiling_bulk_brick_deg r a b ha hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 u huv
      obtain ⟨c1, c2, hne, hpair⟩ := brickRel_common_pair h2 hrel
      have hc1_rel : brickRel i j c1.1 c1.2 ∧ brickRel a b c1.1 c1.2 := (hpair c1).mpr (Or.inl rfl)
      have hc2_rel : brickRel i j c2.1 c2.2 ∧ brickRel a b c2.1 c2.2 := (hpair c2).mpr (Or.inr rfl)
      have hb_c : ∀ c : ℤ × ℤ, brickRel i j c.1 c.2 →
          c.1 < 0 ∧ -(r : ℤ) ≤ 2 * c.1 ∧ 2 * c.1 ≤ -2 ∧ -(r : ℤ) ≤ 2 * c.2 ∧ 2 * c.2 + 2 ≤ r := by
        intro c hc; unfold brickRel brickX0 brickX1 at hc; split_ifs at hc <;> omega
      have hc1b := hb_c c1 hc1_rel.1
      have hc2b := hb_c c2 hc2_rel.1
      let w1 : ↥(brickTriTiling.window r) := ⟨.brick c1.1 c1.2 hc1b.1, brick_mem_window r c1.1 c1.2 hc1b.1 hc1b.2.1 hc1b.2.2.1 hc1b.2.2.2.1 hc1b.2.2.2.2⟩
      let w2 : ↥(brickTriTiling.window r) := ⟨.brick c2.1 c2.2 hc2b.1, brick_mem_window r c2.1 c2.2 hc2b.1 hc2b.2.1 hc2b.2.2.1 hc2b.2.2.2.1 hc2b.2.2.2.2⟩
      have hset : (brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u = {w1, w2} := by
        apply Finset.ext; intro w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw1, hw2⟩
          cases hwv : w.1 with
          | triL _ _ _ => exact absurd (by rw [← hwv]; exact hw1) (brick_not_adj_tri (Or.inl (by omega))).1
          | triU _ _ _ => exact absurd (by rw [← hwv]; exact hw1) (brick_not_adj_tri (Or.inl (by omega))).2
          | brick x y hx =>
            have hr1 : brickRel i j x y := brick_adj_iff_rel.mp (by rw [← hwv]; exact hw1)
            have hr2 : brickRel a b x y := brick_adj_iff_rel.mp (by rw [← hwv, ← huv]; exact hw2)
            rcases (hpair (x, y)).mp ⟨hr1, hr2⟩ with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            · left; exact Subtype.ext hwv
            · right; exact Subtype.ext hwv
        · rintro (rfl | rfl)
          · exact ⟨brick_adj_iff_rel.mpr hc1_rel.1, by change brickTriTiling.dual.Adj u.1 w1.1; rw [huv]; exact brick_adj_iff_rel.mpr hc1_rel.2⟩
          · exact ⟨brick_adj_iff_rel.mpr hc2_rel.1, by change brickTriTiling.dual.Adj u.1 w2.1; rw [huv]; exact brick_adj_iff_rel.mpr hc2_rel.2⟩
      have hwne : w1 ≠ w2 := fun e => by
        have hc := congrArg (fun z : ↥(brickTriTiling.window r) => cellCoord z.1) e
        simp only [w1, w2, cellCoord, Prod.mk.injEq] at hc
        exact hne (Prod.ext hc.2.1 hc.2.2)
      rw [hdu, hset, Finset.card_pair hwne]
  have hsum : ∑ u ∈ (brickTriTiling.patch r).neighborFinset v,
      (((brickTriTiling.patch r).neighborFinset u).card - 1 -
        ((brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u).card) = 18 := by
    calc ∑ u ∈ (brickTriTiling.patch r).neighborFinset v, _
        = ∑ _u ∈ (brickTriTiling.patch r).neighborFinset v, (3 : ℕ) :=
          Finset.sum_congr rfl (fun u hu => hterm u hu)
      _ = ((brickTriTiling.patch r).neighborFinset v).card * 3 := by simp
      _ = 18 := by rw [hd_v]
  convert hsum

private lemma brickTriTiling_bulk_triL_deg (r : ℕ) (a b : ℤ) (ha : 0 ≤ a)
    (a1 : 1 ≤ a) (a2 : 2 * a + 4 ≤ r) (b1 : -(r : ℤ) + 4 ≤ 2 * b) (b2 : 2 * b + 4 ≤ r)
    (u : ↥(brickTriTiling.window r)) (hu : u.1 = .triL a b ha) :
    ((brickTriTiling.patch r).neighborFinset u).card = 3 := by
  let f : Fin 3 → ↥(brickTriTiling.window r) := fun k => match k with
    | 0 => ⟨.triU a b ha, tri_mem_window r a b ha true (by omega) (by omega) (by omega)⟩
    | 1 => ⟨.triU a (b - 1) ha, tri_mem_window r a (b - 1) ha true (by omega) (by omega) (by omega)⟩
    | 2 => ⟨.triU (a + 1) b (by omega), tri_mem_window r (a + 1) b (by omega) true (by omega) (by omega) (by omega)⟩
  have hfinj : Function.Injective f := by
    intro x y h
    have hc := congrArg (fun z : ↥(brickTriTiling.window r) => cellCoord z.1) h
    fin_cases x <;> fin_cases y <;> simp only [f, cellCoord, Prod.mk.injEq] at hc <;> first | rfl | omega
  have hset : (brickTriTiling.patch r).neighborFinset u = Finset.univ.image f := by
    apply Finset.ext; intro w
    constructor
    · intro hw
      have hadj : brickTriTiling.dual.Adj (.triL a b ha) w.1 := by
        rw [← hu]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) u w).mp hw
      refine Finset.mem_image.mpr ?_
      cases hwv : w.1 with
      | brick _ _ _ => rw [hwv] at hadj; exact absurd hadj.symm (brick_not_adj_tri (Or.inr a1)).1
      | triL _ _ _ => rw [hwv] at hadj; exact absurd hadj tri_adj_triL_triL
      | triU c d hc =>
        rw [hwv] at hadj
        rcases triL_adj_triU_iff.mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, Finset.mem_univ _, Subtype.ext (by dsimp [f]; exact hwv.symm)⟩
        · exact ⟨1, Finset.mem_univ _, Subtype.ext (by dsimp [f]; rw [hwv]; congr 1; omega)⟩
        · exact ⟨2, Finset.mem_univ _, Subtype.ext (by dsimp [f]; exact hwv.symm)⟩
    · intro hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      refine (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) u (f k)).mpr ?_
      change brickTriTiling.dual.Adj u.1 (f k).1; rw [hu]
      fin_cases k <;> exact triL_adj_triU_iff.mpr (by simp [f])
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma brickTriTiling_bulk_triU_deg (r : ℕ) (a b : ℤ) (ha : 0 ≤ a)
    (a1 : 1 ≤ a) (a2 : 2 * a + 4 ≤ r) (b1 : -(r : ℤ) + 4 ≤ 2 * b) (b2 : 2 * b + 4 ≤ r)
    (u : ↥(brickTriTiling.window r)) (hu : u.1 = .triU a b ha) :
    ((brickTriTiling.patch r).neighborFinset u).card = 3 := by
  let f : Fin 3 → ↥(brickTriTiling.window r) := fun k => match k with
    | 0 => ⟨.triL a b ha, tri_mem_window r a b ha false (by omega) (by omega) (by omega)⟩
    | 1 => ⟨.triL a (b + 1) ha, tri_mem_window r a (b + 1) ha false (by omega) (by omega) (by omega)⟩
    | 2 => ⟨.triL (a - 1) b (by omega), tri_mem_window r (a - 1) b (by omega) false (by omega) (by omega) (by omega)⟩
  have hfinj : Function.Injective f := by
    intro x y h
    have hc := congrArg (fun z : ↥(brickTriTiling.window r) => cellCoord z.1) h
    fin_cases x <;> fin_cases y <;> simp only [f, cellCoord, Prod.mk.injEq] at hc <;> first | rfl | omega
  have hset : (brickTriTiling.patch r).neighborFinset u = Finset.univ.image f := by
    apply Finset.ext; intro w
    constructor
    · intro hw
      have hadj : brickTriTiling.dual.Adj (.triU a b ha) w.1 := by
        rw [← hu]; exact (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) u w).mp hw
      refine Finset.mem_image.mpr ?_
      cases hwv : w.1 with
      | brick _ _ _ => rw [hwv] at hadj; exact absurd hadj.symm (brick_not_adj_tri (Or.inr a1)).2
      | triU _ _ _ => rw [hwv] at hadj; exact absurd hadj tri_adj_triU_triU
      | triL c d hc =>
        rw [hwv] at hadj
        rcases triL_adj_triU_iff.mp hadj.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, Finset.mem_univ _, Subtype.ext (by dsimp [f]; exact hwv.symm)⟩
        · exact ⟨1, Finset.mem_univ _, Subtype.ext (by dsimp [f]; rw [hwv])⟩
        · exact ⟨2, Finset.mem_univ _, Subtype.ext (by dsimp [f]; rw [hwv]; congr 1; omega)⟩
    · intro hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      refine (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) u (f k)).mpr ?_
      change brickTriTiling.dual.Adj u.1 (f k).1; rw [hu]
      fin_cases k <;> exact (triL_adj_triU_iff.mpr (by simp [f])).symm
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma brickTriTiling_bulk_tri_params (r : ℕ) (i j : ℤ) (hi : 0 ≤ i) (upper : Bool)
    (h1 : 2 ≤ i) (h2 : 2 * i + 6 ≤ r) (h3 : -(r : ℤ) + 6 ≤ 2 * j) (h4 : 2 * j + 6 ≤ r) :
    let v : ↥(brickTriTiling.window r) := ⟨if upper then .triU i j hi else .triL i j hi,
      tri_mem_window r i j hi upper (by omega) (by omega) (by omega)⟩
    ((brickTriTiling.patch r).neighborFinset v).card = 3 ∧
    p2Count (brickTriTiling.patch r) v = 6 := by
  intro v
  cases upper
  · have hdv := brickTriTiling_bulk_triL_deg r i j hi (by omega) (by omega) (by omega) (by omega) v rfl
    refine ⟨hdv, ?_⟩
    rw [p2Count_eq_nbr_sum]
    have ht : ∀ u ∈ (brickTriTiling.patch r).neighborFinset v,
        (((brickTriTiling.patch r).neighborFinset u).card - 1 -
          ((brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u).card) = 2 := by
      intro u hu
      have hadj : brickTriTiling.dual.Adj (.triL i j hi) u.1 := (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v u).mp hu
      cases huv : u.1 with
      | brick _ _ _ => rw [huv] at hadj; exact absurd hadj.symm (brick_not_adj_tri (Or.inr (by omega))).1
      | triL _ _ _ => rw [huv] at hadj; exact absurd hadj tri_adj_triL_triL
      | triU a b ha =>
        rw [huv] at hadj
        have hab := triL_adj_triU_iff.mp hadj
        have hdu : ((brickTriTiling.patch r).neighborFinset u).card = 3 :=
          brickTriTiling_bulk_triU_deg r a b ha (by rcases hab with _ | _ | _ <;> omega) (by rcases hab with _ | _ | _ <;> omega)
            (by rcases hab with _ | _ | _ <;> omega) (by rcases hab with _ | _ | _ <;> omega) u huv
        have htri : (brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u = ∅ := by
          apply Finset.ext; intro w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
          intro hw1 hw2
          cases hwv : w.1 with
          | brick _ _ _ => exact absurd (by change brickTriTiling.dual.Adj _ _; rw [← hwv]; exact hw1 : brickTriTiling.dual.Adj (.triL i j hi) _).symm (brick_not_adj_tri (Or.inr (by omega))).1
          | triL _ _ _ => exact absurd (by change brickTriTiling.dual.Adj _ _; rw [← hwv]; exact hw1 : brickTriTiling.dual.Adj (.triL i j hi) _) tri_adj_triL_triL
          | triU _ _ _ => exact absurd (by change brickTriTiling.dual.Adj _ _; rw [← hwv, ← huv]; exact hw2 : brickTriTiling.dual.Adj (.triU a b ha) _) tri_adj_triU_triU
        rw [hdu, htri]; simp
    have hsum_eq : ∑ u ∈ (brickTriTiling.patch r).neighborFinset v,
        (((brickTriTiling.patch r).neighborFinset u).card - 1 -
          ((brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u).card) = 6 := by
      rw [Finset.sum_congr rfl ht, Finset.sum_const, hdv]; simp
    convert hsum_eq
  · have hdv := brickTriTiling_bulk_triU_deg r i j hi (by omega) (by omega) (by omega) (by omega) v rfl
    refine ⟨hdv, ?_⟩
    rw [p2Count_eq_nbr_sum]
    have ht : ∀ u ∈ (brickTriTiling.patch r).neighborFinset v,
        (((brickTriTiling.patch r).neighborFinset u).card - 1 -
          ((brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u).card) = 2 := by
      intro u hu
      have hadj : brickTriTiling.dual.Adj (.triU i j hi) u.1 := (SimpleGraph.mem_neighborFinset (brickTriTiling.patch r) v u).mp hu
      cases huv : u.1 with
      | brick _ _ _ => rw [huv] at hadj; exact absurd hadj.symm (brick_not_adj_tri (Or.inr (by omega))).2
      | triU _ _ _ => rw [huv] at hadj; exact absurd hadj tri_adj_triU_triU
      | triL a b ha =>
        rw [huv] at hadj
        have hab := triL_adj_triU_iff.mp hadj.symm
        have hdu : ((brickTriTiling.patch r).neighborFinset u).card = 3 :=
          brickTriTiling_bulk_triL_deg r a b ha (by rcases hab with _ | _ | _ <;> omega) (by rcases hab with _ | _ | _ <;> omega)
            (by rcases hab with _ | _ | _ <;> omega) (by rcases hab with _ | _ | _ <;> omega) u huv
        have htri : (brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u = ∅ := by
          apply Finset.ext; intro w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
          intro hw1 hw2
          cases hwv : w.1 with
          | brick _ _ _ => exact absurd (by change brickTriTiling.dual.Adj _ _; rw [← hwv]; exact hw1 : brickTriTiling.dual.Adj (.triU i j hi) _).symm (brick_not_adj_tri (Or.inr (by omega))).2
          | triU _ _ _ => exact absurd (by change brickTriTiling.dual.Adj _ _; rw [← hwv]; exact hw1 : brickTriTiling.dual.Adj (.triU i j hi) _) tri_adj_triU_triU
          | triL _ _ _ => exact absurd (by change brickTriTiling.dual.Adj _ _; rw [← hwv, ← huv]; exact hw2 : brickTriTiling.dual.Adj (.triL a b ha) _) tri_adj_triL_triL
        rw [hdu, htri]; simp
    have hsum_eq : ∑ u ∈ (brickTriTiling.patch r).neighborFinset v,
        (((brickTriTiling.patch r).neighborFinset u).card - 1 -
          ((brickTriTiling.patch r).neighborFinset v ∩ (brickTriTiling.patch r).neighborFinset u).card) = 6 := by
      rw [Finset.sum_congr rfl ht, Finset.sum_const, hdv]; simp
    convert hsum_eq

/-! ## Section 7: `cornerMean U → 4`, `HasMean` via `⨆ R` monotonicity, and `OMA.solution` -/

/-- Exact helper: if `|a r - L| ≤ ε_R + C_R / r` for every `R ≥ R0` and `ε_R → 0`,
then `a r → L`. -/
private lemma tendsto_of_approx {a : ℕ → ℝ} {L : ℝ} (ε C : ℕ → ℝ) (R0 : ℕ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hC : ∀ R ≥ R0, 0 ≤ C R)
    (hbound : ∀ R ≥ R0, ∀ r : ℕ, 0 < r → |a r - L| ≤ ε R + C R / r) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hε2 : ∀ᶠ R in atTop, |ε R| < δ / 2 := by
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hε (δ / 2) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨N0, fun R hR => by simpa [Real.dist_eq] using hN0 R hR⟩
  obtain ⟨R, hRε, hR0⟩ := (hε2.and (Filter.eventually_ge_atTop R0)).exists
  have hεR : ε R < δ / 2 := (abs_lt.mp hRε).2
  let N : ℕ := Nat.ceil (2 * C R / δ) + 1
  refine ⟨N, fun r hr => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrge : 2 * C R / δ < (r : ℝ) := by
    have h1 : 2 * C R / δ ≤ (Nat.ceil (2 * C R / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * C R / δ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hdiv : C R / (r : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hrpos]
    have := (div_lt_iff₀ hδ).mp hrge
    linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound R hR0 r (by omega)) (by linarith)

/-- Exact helper: `Tendsto (a : ℕ → ℝ) atTop (𝓝 L)` implies `Tendsto (ofReal ∘ a) atTop (𝓝 (ofReal L))`. -/
private lemma tendsto_ofReal_of_tendsto {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun r => ENNReal.ofReal (a r)) atTop (𝓝 (ENNReal.ofReal L)) :=
  ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

/-- Average of bounded values `f : α → ℝ` (`0 ≤ f ≤ M`) over `S` matches `L` up to
bad fraction `|S \ G| / |S|`. -/
private lemma avg_diff_bound {α : Type*} [DecidableEq α] (S G : Finset α) (hGS : G ⊆ S)
    (hS : S.Nonempty) (f : α → ℝ) (L M : ℝ) (hf0 : ∀ x ∈ S, 0 ≤ f x) (hfM : ∀ x ∈ S, f x ≤ M)
    (hL0 : 0 ≤ L) (hLM : L ≤ M) (ε : ℝ) (hε : 0 ≤ ε)
    (hgood : ∀ x ∈ G, |f x - L| ≤ ε) :
    |(∑ x ∈ S, f x) / S.card - L| ≤ ε + M * ((S \ G).card : ℝ) / S.card := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have h1 : (∑ x ∈ S, f x) / S.card - L = (∑ x ∈ S, (f x - L)) / S.card := by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul]
    field_simp [hSc.ne']
  rw [h1, abs_div, abs_of_pos hSc]
  calc |∑ x ∈ S, (f x - L)| / S.card
      ≤ (∑ x ∈ S, |f x - L|) / S.card :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hSc.le
    _ = ((∑ x ∈ G, |f x - L|) + (∑ x ∈ S \ G, |f x - L|)) / S.card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hGS]
    _ ≤ (G.card * ε + (S \ G).card * M) / S.card := by
        apply div_le_div_of_nonneg_right _ hSc.le
        apply add_le_add
        · calc ∑ x ∈ G, |f x - L| ≤ ∑ _x ∈ G, ε := Finset.sum_le_sum hgood
            _ = G.card * ε := by simp [Finset.sum_const, nsmul_eq_mul]
        · calc ∑ x ∈ S \ G, |f x - L| ≤ ∑ _x ∈ S \ G, M := by
                apply Finset.sum_le_sum; intro x hx
                have hxS := (Finset.mem_sdiff.mp hx).1
                rw [abs_le]; constructor <;> linarith [hf0 x hxS, hfM x hxS]
            _ = (S \ G).card * M := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card * ε + (S \ G).card * M) / S.card := by
        apply div_le_div_of_nonneg_right _ hSc.le
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hGS) hε) le_rfl
    _ = ε + M * ((S \ G).card : ℝ) / S.card := by field_simp [hSc.ne']

/-- Walk displacement bound in `sqTiling`: `|w.1 - v.1| ≤ p.length` and `|w.2 - v.2| ≤ p.length`. -/
private lemma sqTiling_walk_dist {v w : ℤ × ℤ} (p : sqTiling.dual.Walk v w) :
    |w.1 - v.1| ≤ p.length ∧ |w.2 - v.2| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b d hab rest ih =>
    have ha := (sqTiling_adj_iff a b).mp hab
    have hstep : |b.1 - a.1| ≤ 1 ∧ |b.2 - a.2| ≤ 1 := by
      rcases ha with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> constructor <;> rw [abs_le] <;> constructor <;> omega
    have hlen : ((SimpleGraph.Walk.cons hab rest).length : ℤ) = (rest.length : ℤ) + 1 := by
      dsimp only [SimpleGraph.Walk.length]; push_cast; rfl
    rcases ih with ⟨ih1, ih2⟩; rcases hstep with ⟨hs1, hs2⟩
    rw [abs_le] at ih1 ih2 hs1 hs2
    have h1l : -(rest.length : ℤ) ≤ d.1 - b.1 := ih1.1
    have h1r : d.1 - b.1 ≤ (rest.length : ℤ) := ih1.2
    have h2l : -(rest.length : ℤ) ≤ d.2 - b.2 := ih2.1
    have h2r : d.2 - b.2 ≤ (rest.length : ℤ) := ih2.2
    exact ⟨(abs_le.mpr ⟨by linarith [h1l, hs1.1], by linarith [h1r, hs1.2]⟩ :
        |d.1 - a.1| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl),
      (abs_le.mpr ⟨by linarith [h2l, hs2.1], by linarith [h2r, hs2.2]⟩ :
        |d.2 - a.2| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)⟩

private lemma sq_zero_mem (r : ℕ) : ((0 : ℤ), (0 : ℤ)) ∈ sqTiling.window r :=
  (mem_planeTiling_window sqTiling r (0, 0)).mpr
    ⟨((0 : ℝ), (0 : ℝ)), by simp [sqTiling, rectTile, rectSet], by simp [windowBox, Prod.le_def]⟩

/-- Canonical `R`-ball truncation expectation for `sqTiling`. -/
private noncomputable def aSq (R : ℕ) : ℝ :=
  colorExp 10000 (truncCluster (sqTiling.patch (R + 2)) R ⟨(0, 0), sq_zero_mem (R + 2)⟩)

/-- For any `v` with `|v.1|, |v.2| ≤ r - R - 2`, `E[truncCluster R v]` in `sqTiling.patch r` equals `aSq R`. -/
private lemma sqTiling_bulk_trunc_eq (r R : ℕ) (hR : 0 < R) (v : ↥(sqTiling.window r))
    (h1 : -(r : ℤ) + R + 2 ≤ v.1.1) (h2 : v.1.1 ≤ (r : ℤ) - R - 2)
    (h3 : -(r : ℤ) + R + 2 ≤ v.1.2) (h4 : v.1.2 ≤ (r : ℤ) - R - 2) :
    colorExp 10000 (truncCluster (sqTiling.patch r) R v) = aSq R := by
  unfold aSq
  let v0 : ↥(sqTiling.window (R + 2)) := ⟨(0, 0), sq_zero_mem (R + 2)⟩
  have hmem_r : ∀ dx dy : ℤ, |dx| ≤ R → |dy| ≤ R → (v.1.1 + dx, v.1.2 + dy) ∈ sqTiling.window r := by
    intro dx dy hx hy
    have hmem : (v.1.1 + dx, v.1.2 + dy) ∈ Finset.Icc (-(r : ℤ) - 1, -(r : ℤ) - 1) ((r : ℤ), (r : ℤ)) := by
      rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]; rw [abs_le] at hx hy; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    exact Eq.mpr (congrArg (fun s : Finset (ℤ × ℤ) => (v.1.1 + dx, v.1.2 + dy) ∈ s) (sqTiling_window r)) hmem
  have hmem_0 : ∀ dx dy : ℤ, |dx| ≤ R → |dy| ≤ R → (dx, dy) ∈ sqTiling.window (R + 2) := by
    intro dx dy hx hy
    have hmem : (dx, dy) ∈ Finset.Icc (-((R + 2 : ℕ) : ℤ) - 1, -((R + 2 : ℕ) : ℤ) - 1) (((R + 2 : ℕ) : ℤ), ((R + 2 : ℕ) : ℤ)) := by
      rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]; rw [abs_le] at hx hy; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    exact Eq.mpr (congrArg (fun s : Finset (ℤ × ℤ) => (dx, dy) ∈ s) (sqTiling_window (R + 2))) hmem
  let B1 : Finset ↥(sqTiling.window r) :=
    Finset.univ.filter fun w => |w.1.1 - v.1.1| ≤ R ∧ |w.1.2 - v.1.2| ≤ R
  let B2 : Finset ↥(sqTiling.window (R + 2)) :=
    Finset.univ.filter fun w => |w.1.1| ≤ R ∧ |w.1.2| ≤ R
  let e : ↥B1 ≃ ↥B2 :=
    { toFun := fun ⟨w, hw⟩ =>
        have hwp := (Finset.mem_filter.mp hw).2
        ⟨⟨(w.1.1 - v.1.1, w.1.2 - v.1.2), hmem_0 _ _ hwp.1 hwp.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp.1, hwp.2⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        have hwp := (Finset.mem_filter.mp hw).2
        ⟨⟨(v.1.1 + w.1.1, v.1.2 + w.1.2), hmem_r _ _ hwp.1 hwp.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwp.1, by simpa using hwp.2⟩⟩
      left_inv := fun ⟨⟨⟨x, y⟩, hx⟩, hw⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring
      right_inv := fun ⟨⟨⟨x, y⟩, hx⟩, hw⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring }
  refine colorExp_trunc_eq_of_ball_iso (sqTiling.patch r) (sqTiling.patch (R + 2)) 10000 R v v0 B1 B2
    (fun w ⟨p, hp⟩ => by
      have hd := sqTiling_walk_dist (p.map (⟨Subtype.val, fun h => h⟩ : sqTiling.patch r →g sqTiling.dual))
      simp only [SimpleGraph.Walk.length_map] at hd
      have hp' : (p.length : ℤ) ≤ R := by exact_mod_cast hp.le
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1.trans hp', hd.2.trans hp'⟩)
    (fun w ⟨p, hp⟩ => by
      have hd := sqTiling_walk_dist (p.map (⟨Subtype.val, fun h => h⟩ : sqTiling.patch (R + 2) →g sqTiling.dual))
      simp only [SimpleGraph.Walk.length_map] at hd
      have hp' : (p.length : ℤ) ≤ R := by exact_mod_cast hp.le
      have hd1 : |w.1.1| ≤ R := by
        have h' : |w.1.1 - v0.1.1| ≤ R := hd.1.trans hp'
        simpa [v0] using h'
      have hd2 : |w.1.2| ≤ R := by
        have h' : |w.1.2 - v0.1.2| ≤ R := hd.2.trans hp'
        simpa [v0] using h'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩)
    e hR (by apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> simp [e, v0]) (fun x y => by
      change sqTiling.dual.Adj x.1.1 y.1.1 ↔ sqTiling.dual.Adj (e x).1.1 (e y).1.1
      rw [sqTiling_adj_iff x.1.1 y.1.1, sqTiling_adj_iff (e x).1.1 (e y).1.1]
      dsimp [e]; omega)

private lemma aSq_mono {R1 R2 : ℕ} (h1 : 0 < R1) (hle : R1 ≤ R2) : aSq R1 ≤ aSq R2 := by
  have heq : aSq R1 = colorExp 10000 (truncCluster (sqTiling.patch (R2 + 2)) R1
      ⟨(0, 0), sq_zero_mem (R2 + 2)⟩) :=
    (sqTiling_bulk_trunc_eq (R2 + 2) R1 h1 _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).symm
  rw [heq]; unfold aSq
  apply colorExp_mono; intro c; apply Finset.sum_le_sum; intro w _
  unfold reachLT; split_ifs with ha hb
  · exact le_rfl
  · obtain ⟨p, hl, hp, hm⟩ := ha; exact absurd ⟨p, by omega, hp, hm⟩ hb
  · norm_num
  · exact le_rfl

private lemma aSq_le_two (R : ℕ) : aSq R ≤ 2 := by
  have h1 := colorExp_trunc_bounds (sqTiling.patch (R + 2)) 4 (sqTiling_deg_le (R + 2)) (by norm_num : 4 < 10000)
    ⟨(0, 0), sq_zero_mem (R + 2)⟩ R
  have h2 := colorExp_cells_le (sqTiling.patch (R + 2)) 4 (sqTiling_deg_le (R + 2)) (by norm_num : 4 < 10000)
    ⟨(0, 0), sq_zero_mem (R + 2)⟩
  have h3 : (1 : ℝ) / (1 - (4 : ℝ) / 10000) ≤ 2 := by norm_num
  unfold aSq; linarith only [h1.1, h2, h3]

private noncomputable def L_T : ℝ := ⨆ R : ℕ, aSq R

private lemma aSq_tendsto : Tendsto aSq atTop (𝓝 L_T) := by
  have hbdd : BddAbove (range aSq) := ⟨2, by rintro _ ⟨R, rfl⟩; exact aSq_le_two R⟩
  have hbdd1 : BddAbove (range fun R => aSq (R + 1)) := ⟨2, by rintro _ ⟨R, rfl⟩; exact aSq_le_two (R + 1)⟩
  have hlim : Tendsto (fun R => aSq (R + 1)) atTop (𝓝 (⨆ R : ℕ, aSq (R + 1))) :=
    tendsto_atTop_ciSup (fun m n hmn => aSq_mono (by omega) (by omega)) hbdd1
  have hsup : (⨆ R : ℕ, aSq (R + 1)) = L_T := by
    apply le_antisymm
    · exact ciSup_le fun R => le_ciSup hbdd (R + 1)
    · refine ciSup_le fun R => ?_
      cases R with
      | zero =>
        have h0 : aSq 0 = 0 := by unfold aSq colorExp truncCluster reachLT; simp
        have h1 : 0 ≤ aSq 1 := by unfold aSq colorExp; apply div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold reachLT; split_ifs <;> norm_num) (by positivity)
        rw [h0]; exact h1.trans (le_ciSup hbdd1 0)
      | succ n => exact le_ciSup hbdd1 n
  rw [← hsup]
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

private lemma card_Icc_prod (a1 b1 a2 b2 : ℤ) :
    (Finset.Icc (a1, b1) (a2, b2)).card = (a2 + 1 - a1).toNat * (b2 + 1 - b1).toNat := by
  have heq : Finset.Icc (a1, b1) (a2, b2) = Finset.Icc a1 a2 ×ˢ Finset.Icc b1 b2 := by
    apply Finset.ext; rintro ⟨x, y⟩
    simp only [Finset.mem_Icc, Prod.le_def, Finset.mem_product]; tauto
  rw [heq, Finset.card_product, Int.card_Icc, Int.card_Icc]

private lemma sqTiling_hasMean : HasMean sqTiling .cell 10000 (ENNReal.ofReal L_T) := by
  unfold HasMean
  apply tendsto_ofReal_of_tendsto
  simp_rw [meanOverColors_cell_eq]
  have hL0 : 0 ≤ L_T := by
    have h1 : 0 ≤ aSq 1 := by
      unfold aSq colorExp; apply div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold reachLT; split_ifs <;> norm_num) (by positivity)
    exact h1.trans (le_ciSup (⟨2, by rintro _ ⟨R, rfl⟩; exact aSq_le_two R⟩ : BddAbove (range aSq)) 1)
  have hL2 : L_T ≤ 2 := ciSup_le aSq_le_two
  let ε : ℕ → ℝ := fun R => |aSq R - L_T| + ((4 : ℝ) / 10000) ^ R / (1 - (4 : ℝ) / 10000)
  let C : ℕ → ℝ := fun R => 2 * (4 * (R : ℝ) + 12)
  refine tendsto_of_approx ε C 1 ?_ (fun R _ => by dsimp [C]; positivity) ?_
  · have h1 : Tendsto (fun R => |aSq R - L_T|) atTop (𝓝 0) := by
      have := aSq_tendsto.sub (tendsto_const_nhds (x := L_T)); simpa [sub_self] using this.abs
    have h2 : Tendsto (fun R => ((4 : ℝ) / 10000) ^ R / (1 - (4 : ℝ) / 10000)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 10000) (by norm_num)).div_const (1 - (4 : ℝ) / 10000)
      simpa using this
    simpa [ε] using h1.add h2
  · intro R hR r hr
    by_cases hbig : R + 3 ≤ r
    · let S : Finset ↥(sqTiling.window r) := Finset.univ
      let G : Finset ↥(sqTiling.window r) := Finset.univ.filter fun v =>
        -(r : ℤ) + R + 2 ≤ v.1.1 ∧ v.1.1 ≤ (r : ℤ) - R - 2 ∧
        -(r : ℤ) + R + 2 ≤ v.1.2 ∧ v.1.2 ≤ (r : ℤ) - R - 2
      have hcardS : S.card = (2 * r + 2) ^ 2 := by
        have hS1 : S.card = (sqTiling.window r).card := by simp [S]
        rw [hS1, sqTiling_window]
        have hcp := card_Icc_prod (-(r : ℤ) - 1) (-(r : ℤ) - 1) (r : ℤ) (r : ℤ)
        refine hcp.trans ?_
        have : ((r : ℤ) + 1 - (-(r : ℤ) - 1)).toNat = 2 * r + 2 := by omega
        rw [this]; ring
      have hcardG : G.card = (2 * (r - R - 2) + 1) ^ 2 := by
        have himg : G.image Subtype.val =
            Finset.Icc (-(r : ℤ) + R + 2, -(r : ℤ) + R + 2) ((r : ℤ) - R - 2, (r : ℤ) - R - 2) := by
          apply Finset.ext; rintro ⟨x, y⟩
          constructor
          · intro hx
            obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hx
            have hp := (Finset.mem_filter.mp hw).2
            rw [← hwe]; exact (Finset.mem_Icc (a := (-(r : ℤ) + R + 2, -(r : ℤ) + R + 2)) (b := ((r : ℤ) - R - 2, (r : ℤ) - R - 2))).mpr ⟨⟨hp.1, hp.2.2.1⟩, ⟨hp.2.1, hp.2.2.2⟩⟩
          · intro hx
            obtain ⟨⟨a, c⟩, ⟨b, d⟩⟩ := (Finset.mem_Icc (a := (-(r : ℤ) + R + 2, -(r : ℤ) + R + 2)) (b := ((r : ℤ) - R - 2, (r : ℤ) - R - 2))).mp hx
            have hmem : (x, y) ∈ sqTiling.window r :=
              Eq.mpr (congrArg (fun s : Finset (ℤ × ℤ) => (x, y) ∈ s) (sqTiling_window r))
                ((Finset.mem_Icc (a := (-(r : ℤ) - 1, -(r : ℤ) - 1)) (b := ((r : ℤ), (r : ℤ)))).mpr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
            exact Finset.mem_image.mpr ⟨⟨(x, y), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, c, d⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
        have hcp := card_Icc_prod (-(r : ℤ) + R + 2) (-(r : ℤ) + R + 2) ((r : ℤ) - R - 2) ((r : ℤ) - R - 2)
        refine hcp.trans ?_
        have : ((r : ℤ) - R - 2 + 1 - (-(r : ℤ) + R + 2)).toNat = 2 * (r - R - 2) + 1 := by omega
        rw [this]; ring
      have hdiff_frac : 2 * ((S \ G).card : ℝ) / S.card ≤ C R / r := by
        have hsdiff : (S \ G).card = S.card - G.card := Finset.card_sdiff_of_subset (Finset.subset_univ G)
        rw [hsdiff, hcardS, hcardG]
        have hle : (2 * (r - R - 2) + 1) ^ 2 ≤ (2 * r + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hdiff_nat : (2 * r + 2) ^ 2 - (2 * (r - R - 2) + 1) ^ 2 ≤
            (4 * R + 12) * (2 * r + 2) := by
          have hbigz : (R : ℤ) + 3 ≤ r := by exact_mod_cast hbig
          zify [hle]
          have hsubz : ((r - R - 2 : ℕ) : ℤ) = (r : ℤ) - R - 2 := by omega
          rw [hsubz]
          nlinarith only [hbigz]
        have h1 : (((2 * r + 2) ^ 2 - (2 * (r - R - 2) + 1) ^ 2 : ℕ) : ℝ) ≤
            ((4 * R + 12) * (2 * r + 2) : ℕ) := by exact_mod_cast hdiff_nat
        have hrp : (0 : ℝ) < r := by exact_mod_cast hr
        have hsp : (0 : ℝ) < (2 * (r : ℝ) + 2) ^ 2 := by positivity
        have hden : (r : ℝ) ≤ 2 * r + 2 := by linarith
        rw [Nat.cast_sub hle] at h1
        push_cast at h1
        rw [Nat.cast_sub hle]
        push_cast
        rw [div_le_div_iff₀ hsp hrp]
        dsimp [C]; nlinarith only [h1, hden, hrp]
      have havg := avg_diff_bound S G (Finset.subset_univ G)
        ⟨⟨(0, 0), sq_zero_mem r⟩, Finset.mem_univ _⟩
        (fun v => colorExp 10000 (fun c => (cellsInCluster (monoGraph (sqTiling.patch r) c) v : ℝ)))
        L_T 2
        (fun v _ => by unfold colorExp; apply div_nonneg (Finset.sum_nonneg fun _ _ => by unfold cellsInCluster; positivity) (by positivity))
        (fun v _ => (colorExp_cells_le (sqTiling.patch r) 4 (sqTiling_deg_le r) (by norm_num : 4 < 10000) v).trans (by norm_num))
        hL0 hL2 (ε R) (by dsimp [ε]; positivity)
        (fun v hv => by
          have hp := (Finset.mem_filter.mp hv).2
          have htr := sqTiling_bulk_trunc_eq r R hR v hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
          have htb := colorExp_trunc_bounds (sqTiling.patch r) 4 (sqTiling_deg_le r) (by norm_num : 4 < 10000) v R
          rw [htr] at htb
          dsimp [ε]
          have := abs_sub_le (colorExp 10000 (fun c => (cellsInCluster (monoGraph (sqTiling.patch r) c) v : ℝ))) (aSq R) L_T
          rw [abs_of_nonneg htb.1] at this
          linarith only [this, htb.2])
      have hSc_eq : (S.card : ℝ) = (Fintype.card ↥(sqTiling.window r) : ℝ) := by simp [S]
      rw [hSc_eq] at havg hdiff_frac
      exact havg.trans (by linarith only [hdiff_frac])
    · -- Small r < R + 3: trivial bound |avg - L_T| ≤ 2 ≤ C R / r
      have hSc : (0 : ℝ) < Fintype.card ↥(sqTiling.window r) := by
        haveI : Nonempty ↥(sqTiling.window r) := ⟨⟨(0, 0), sq_zero_mem r⟩⟩
        exact_mod_cast Fintype.card_pos (α := ↥(sqTiling.window r))
      have h0 : 0 ≤ (∑ v : ↥(sqTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (sqTiling.patch r) c) v : ℝ))) / Fintype.card ↥(sqTiling.window r) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => by unfold colorExp; apply div_nonneg (Finset.sum_nonneg fun _ _ => by unfold cellsInCluster; positivity) (by positivity)) hSc.le
      have h2 : (∑ v : ↥(sqTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (sqTiling.patch r) c) v : ℝ))) / Fintype.card ↥(sqTiling.window r) ≤ 2 := by
        rw [div_le_iff₀ hSc]
        calc ∑ v : ↥(sqTiling.window r), _ ≤ ∑ _v : ↥(sqTiling.window r), (2 : ℝ) :=
              Finset.sum_le_sum fun v _ => (colorExp_cells_le (sqTiling.patch r) 4 (sqTiling_deg_le r) (by norm_num : 4 < 10000) v).trans (by norm_num)
          _ = 2 * Fintype.card ↥(sqTiling.window r) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hbig_le : (r : ℝ) ≤ (R : ℝ) + 2 := by exact_mod_cast (by omega : r ≤ R + 2)
      have hrp : (0 : ℝ) < r := by exact_mod_cast hr
      have hcr : 2 ≤ C R / r := by rw [le_div_iff₀ hrp]; dsimp [C]; linarith
      have habs : |(∑ v : ↥(sqTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (sqTiling.patch r) c) v : ℝ))) / Fintype.card ↥(sqTiling.window r) - L_T| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hε0 : 0 ≤ ε R := by dsimp [ε]; positivity
      linarith

private lemma L_T_lower_bound :
    (1 : ℝ) + 4 / 10000 + 12 / (10000 : ℝ) ^ 2 - 48 / (10000 : ℝ) ^ 3 -
      ((4 : ℝ) / 10000) ^ 3 / (1 - (4 : ℝ) / 10000) ≤ L_T := by
  let v0 : ↥(sqTiling.window 5) := ⟨(0, 0), sq_zero_mem 5⟩
  have hbp := sqTiling_bulk_params 5 3 v0 (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by dsimp [v0]; omega)
  have hexp := (colorExp_cells_expansion (sqTiling.patch 5) 4 (sqTiling_deg_le 5) (by norm_num : 4 < 10000) v0).1
  rw [hbp.1, hbp.2] at hexp
  have htr := colorExp_trunc_bounds (sqTiling.patch 5) 4 (sqTiling_deg_le 5) (by norm_num : 4 < 10000) v0 3
  have hle : aSq 3 ≤ L_T := le_ciSup (⟨2, by rintro _ ⟨R, rfl⟩; exact aSq_le_two R⟩ : BddAbove (range aSq)) 3
  have h4 : (1 : ℝ) + 4 / 10000 + 12 / (10000 : ℝ) ^ 2 - 48 / (10000 : ℝ) ^ 3 -
      ((4 : ℝ) / 10000) ^ 3 / (1 - (4 : ℝ) / 10000) ≤ aSq 3 := by
    unfold aSq; norm_num at hexp htr ⊢; linarith only [hexp, htr.2]
  exact h4.trans hle

/-! ## Section 7B: Drop-in blocks for `brickTriTiling_hasCornerMean`, `brickTriTiling_hasMean`, `L_U_upper_bound`, and `OMA.solution` -/

/-! ### Part 1: `brickTriTiling_hasCornerMean` (exact `|Y|` cancellation, `|cornerMean r - 4| ≤ 1 / r`) -/

private lemma uTile_brick_vertex_le (i j : ℤ) (hi : i < 0) :
    ∀ a : Fin (uTile (.brick i j hi)).sideCount,
    ∃ m n : ℤ, m ≤ 0 ∧ (uTile (.brick i j hi)).polygon.vertices a = ((m : ℝ), (2 * n : ℝ)) := by
  by_cases h1 : j % 2 = 0
  · have ht : uTile (.brick i j hi) = rectTile (2 * i) (2 * i + 2) (2 * j) (2 * j + 2) (by linarith) (by linarith) := by
      simp only [uTile, h1, ↓reduceIte]
    rw [ht]; intro a; fin_cases a
    · exact ⟨2 * i, j, by omega, by simp [rectTile, rectV]⟩
    · exact ⟨2 * i + 2, j, by omega, by simp [rectTile, rectV]⟩
    · exact ⟨2 * i + 2, j + 1, by omega, by simp [rectTile, rectV]; push_cast; ring_nf⟩
    · exact ⟨2 * i, j + 1, by omega, by simp [rectTile, rectV]; push_cast; ring_nf⟩
  · by_cases h2 : i = -1
    · subst h2
      have ht : uTile (.brick (-1) j hi) = rectTile (-1) 0 (2 * j) (2 * j + 2) (by norm_num) (by linarith) := by
        simp only [uTile, h1, ↓reduceIte]
      rw [ht]; intro a; fin_cases a
      · exact ⟨-1, j, by omega, by simp [rectTile, rectV]⟩
      · exact ⟨0, j, by omega, by simp [rectTile, rectV]⟩
      · exact ⟨0, j + 1, by omega, by simp [rectTile, rectV]; push_cast; ring_nf⟩
      · exact ⟨-1, j + 1, by omega, by simp [rectTile, rectV]; push_cast; ring_nf⟩
    · have ht : uTile (.brick i j hi) = rectTile (2 * i + 1) (2 * i + 3) (2 * j) (2 * j + 2) (by linarith) (by linarith) := by
        simp only [uTile, h1, h2, ↓reduceIte]
      rw [ht]; intro a; fin_cases a
      · exact ⟨2 * i + 1, j, by omega, by simp [rectTile, rectV]⟩
      · exact ⟨2 * i + 3, j, by omega, by simp [rectTile, rectV]⟩
      · exact ⟨2 * i + 3, j + 1, by omega, by simp [rectTile, rectV]; push_cast; ring_nf⟩
      · exact ⟨2 * i + 1, j + 1, by omega, by simp [rectTile, rectV]; push_cast; ring_nf⟩

private lemma uTile_tri_vertex_even (c : UCell) (hnot : ∀ i j hi, c ≠ .brick i j hi)
    (a : Fin (uTile c).sideCount) :
    ∃ k n : ℤ, 0 ≤ k ∧ (uTile c).polygon.vertices a = ((2 * k : ℝ), (2 * n : ℝ)) := by
  cases c with
  | brick i j hi => exact absurd rfl (hnot i j hi)
  | triL i j hi =>
    fin_cases a
    · exact ⟨i, j, hi, by simp [uTile]⟩
    · exact ⟨i + 1, j, by omega, by simp [uTile]; push_cast; ring⟩
    · exact ⟨i + 1, j + 1, by omega, by simp [uTile]; push_cast; constructor <;> ring⟩
  | triU i j hi =>
    fin_cases a
    · exact ⟨i, j, hi, by simp [uTile]⟩
    · exact ⟨i + 1, j + 1, by omega, by simp [uTile]; push_cast; constructor <;> ring⟩
    · exact ⟨i, j + 1, hi, by simp [uTile]; push_cast; ring⟩

private lemma uTile_mem_window_of_pt {r : ℕ} {c : UCell} {x : Plane}
    (hx : x ∈ (uTile c).region) (hw : x ∈ windowBox r) :
    c ∈ brickTriTiling.window r := by
  change c ∈ (brickTriTiling.finiteWindows r).toFinset
  exact (brickTriTiling.finiteWindows r).mem_toFinset.mpr ⟨x, hx, hw⟩

private lemma brick_corner_exists (r : ℕ) (m n : ℤ) (hm1 : -(r : ℤ) ≤ m) (hm2 : m ≤ -1)
    (hn1 : -(r : ℤ) ≤ 2 * n) (hn2 : 2 * n ≤ r) :
    ∃ c ∈ brickTriTiling.window r, ∃ a : Fin (uTile c).sideCount,
      (uTile c).polygon.vertices a = ((m : ℝ), (2 * n : ℝ)) := by
  have hxw : ((m : ℝ), (2 * n : ℝ)) ∈ windowBox r := by
    simp only [windowBox, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by exact_mod_cast hm1, by exact_mod_cast hn1⟩,
           ⟨by exact_mod_cast (by omega : m ≤ r), by exact_mod_cast hn2⟩⟩
  by_cases hm_ev : m % 2 = 0
  · let i : ℤ := m / 2
    have hi : i < 0 := by omega
    have hm_eq : m = 2 * i := by omega
    by_cases hn_ev : n % 2 = 0
    · have ht : uTile (.brick i n hi) = rectTile (2 * i) (2 * i + 2) (2 * n) (2 * n + 2) (by linarith) (by linarith) := by
        simp only [uTile, hn_ev, ↓reduceIte]
      refine ⟨.brick i n hi, uTile_mem_window_of_pt ?_ hxw, ?_⟩
      · rw [brick_region_eq]
        simp only [brickX0, brickX1, hn_ev, ↓reduceIte, rectSet, Set.mem_prod, Set.mem_Icc, hm_eq]
        push_cast; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rw [ht]; exact ⟨⟨0, by simp [rectTile]⟩, by simp [rectTile, rectV, hm_eq]⟩
    · have hne : (n - 1) % 2 = 0 := by omega
      have ht : uTile (.brick i (n - 1) hi) = rectTile (2 * i) (2 * i + 2) (2 * (n - 1 : ℤ)) (2 * (n - 1 : ℤ) + 2) (by linarith) (by linarith) := by
        simp only [uTile, hne, ↓reduceIte]
      refine ⟨.brick i (n - 1) hi, uTile_mem_window_of_pt ?_ hxw, ?_⟩
      · rw [brick_region_eq]
        simp only [brickX0, brickX1, hne, ↓reduceIte, rectSet, Set.mem_prod, Set.mem_Icc, hm_eq]
        push_cast; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rw [ht]; exact ⟨⟨3, by simp [rectTile]⟩, by simp only [rectTile, rectV, hm_eq]; apply Prod.ext <;> (push_cast; ring)⟩
  · by_cases hm1eq : m = -1
    · subst hm1eq
      by_cases hn_ev : n % 2 = 0
      · have hno : (n - 1) % 2 ≠ 0 := by omega
        have ht : uTile (.brick (-1) (n - 1) (by omega)) = rectTile (-1) 0 (2 * (n - 1 : ℤ)) (2 * (n - 1 : ℤ) + 2) (by norm_num) (by linarith) := by
          simp only [uTile, hno, ↓reduceIte]
        refine ⟨.brick (-1) (n - 1) (by omega), uTile_mem_window_of_pt ?_ hxw, ?_⟩
        · rw [brick_region_eq]
          simp only [brickX0, brickX1, hno, ↓reduceIte, rectSet, Set.mem_prod, Set.mem_Icc]
          push_cast; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rw [ht]; exact ⟨⟨3, by simp [rectTile]⟩, by simp only [rectTile, rectV]; apply Prod.ext <;> (push_cast; ring)⟩
      · have ht : uTile (.brick (-1) n (by omega)) = rectTile (-1) 0 (2 * n) (2 * n + 2) (by norm_num) (by linarith) := by
          simp only [uTile, hn_ev, ↓reduceIte]
        refine ⟨.brick (-1) n (by omega), uTile_mem_window_of_pt ?_ hxw, ?_⟩
        · rw [brick_region_eq]
          simp only [brickX0, brickX1, hn_ev, ↓reduceIte, rectSet, Set.mem_prod, Set.mem_Icc]
          push_cast; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rw [ht]; exact ⟨⟨0, by simp [rectTile]⟩, by simp [rectTile, rectV]⟩
    · let i : ℤ := (m - 1) / 2
      have hi : i < 0 := by omega
      have hine : i ≠ -1 := by omega
      have hm_eq : m = 2 * i + 1 := by omega
      by_cases hn_ev : n % 2 = 0
      · have hno : (n - 1) % 2 ≠ 0 := by omega
        have ht : uTile (.brick i (n - 1) hi) = rectTile (2 * i + 1) (2 * i + 3) (2 * (n - 1 : ℤ)) (2 * (n - 1 : ℤ) + 2) (by linarith) (by linarith) := by
          simp only [uTile, hno, hine, ↓reduceIte]
        refine ⟨.brick i (n - 1) hi, uTile_mem_window_of_pt ?_ hxw, ?_⟩
        · rw [brick_region_eq]
          simp only [brickX0, brickX1, hno, hine, ↓reduceIte, rectSet, Set.mem_prod, Set.mem_Icc, hm_eq]
          push_cast; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rw [ht]; exact ⟨⟨3, by simp [rectTile]⟩, by simp only [rectTile, rectV, hm_eq]; apply Prod.ext <;> (push_cast; ring)⟩
      · have ht : uTile (.brick i n hi) = rectTile (2 * i + 1) (2 * i + 3) (2 * n) (2 * n + 2) (by linarith) (by linarith) := by
          simp only [uTile, hn_ev, hine, ↓reduceIte]
        refine ⟨.brick i n hi, uTile_mem_window_of_pt ?_ hxw, ?_⟩
        · rw [brick_region_eq]
          simp only [brickX0, brickX1, hn_ev, hine, ↓reduceIte, rectSet, Set.mem_prod, Set.mem_Icc, hm_eq]
          push_cast; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rw [ht]; exact ⟨⟨0, by simp [rectTile]⟩, by simp only [rectTile, rectV, hm_eq]; apply Prod.ext <;> (push_cast; ring)⟩

private lemma brickTriTiling_valence_left (r : ℕ) (m n : ℤ)
    (hm1 : -(r : ℤ) ≤ m) (hm2 : m ≤ -1) (hn1 : -(r : ℤ) ≤ 2 * n) (hn2 : 2 * n ≤ r) :
    ((brickTriTiling.window r).filter fun c => ((m : ℝ), (2 * n : ℝ)) ∈ (uTile c).region).card = 3 := by
  have hxw : ((m : ℝ), (2 * n : ℝ)) ∈ windowBox r := by
    simp only [windowBox, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by exact_mod_cast hm1, by exact_mod_cast hn1⟩,
           ⟨by exact_mod_cast (by omega : m ≤ r), by exact_mod_cast hn2⟩⟩
  have hmem_iff : ∀ c : UCell,
      c ∈ (brickTriTiling.window r).filter (fun c => ((m : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) ↔
      ((m : ℝ), (2 * n : ℝ)) ∈ (uTile c).region := fun c =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨uTile_mem_window_of_pt h hxw, h⟩⟩
  have honly_brick : ∀ c : UCell, ((m : ℝ), (2 * n : ℝ)) ∈ (uTile c).region →
      ∃ i j hi, c = .brick i j hi ∧ (j = n ∨ j = n - 1) ∧ brickX0 i j ≤ m ∧ m ≤ brickX1 i j := by
    intro c hc
    have hb := uTile_x_bounds c _ hc
    dsimp only at hb
    cases c with
    | triL i j hi =>
      have h0 : (0 : ℝ) ≤ 2 * i := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * i)
      have hm : (m : ℝ) ≤ -1 := by exact_mod_cast hm2
      linarith [hb.1, h0, hm]
    | triU i j hi =>
      have h0 : (0 : ℝ) ≤ 2 * i := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * i)
      have hm : (m : ℝ) ≤ -1 := by exact_mod_cast hm2
      linarith [hb.1, h0, hm]
    | brick i j hi =>
      have h1 : brickX0 i j ≤ m := by exact_mod_cast hb.1
      have h2 : m ≤ brickX1 i j := by exact_mod_cast hb.2.1
      have h3 : 2 * j ≤ 2 * n := by exact_mod_cast hb.2.2.1
      have h4 : 2 * n ≤ 2 * j + 2 := by exact_mod_cast hb.2.2.2
      exact ⟨i, j, hi, rfl, by omega, h1, h2⟩
  have hbrick_mem : ∀ (i j : ℤ) (hi : i < 0), (j = n ∨ j = n - 1) →
      brickX0 i j ≤ m → m ≤ brickX1 i j → ((m : ℝ), (2 * n : ℝ)) ∈ (uTile (.brick i j hi)).region := by
    intro i j hi hj h1 h2
    rw [brick_region_eq]
    simp only [rectSet, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
           ⟨by exact_mod_cast (by omega : 2 * j ≤ 2 * n), by exact_mod_cast (by omega : 2 * n ≤ 2 * j + 2)⟩⟩
  let jE : ℤ := if n % 2 = 0 then n else n - 1
  let jO : ℤ := if n % 2 = 0 then n - 1 else n
  have hjE_ev : jE % 2 = 0 := by dsimp [jE]; split_ifs <;> omega
  have hjO_od : jO % 2 ≠ 0 := by dsimp [jO]; split_ifs <;> omega
  have hj_cases : ∀ j : ℤ, (j = n ∨ j = n - 1) ↔ (j = jE ∨ j = jO) := by
    intro j; dsimp [jE, jO]; split_ifs <;> omega
  by_cases hm_ev : m % 2 = 0
  · let k : ℤ := m / 2
    let f : Fin 3 → UCell := ![
      .brick (k - 1) jE (by omega),
      .brick k jE (by omega),
      .brick (k - 1) jO (by omega)
    ]
    have hfinj : Function.Injective f := by
      intro a b hab; fin_cases a <;> fin_cases b <;> (try rfl) <;>
        simp [f, jE, jO] at hab <;> (try split_ifs at hab) <;> omega
    have hset : (brickTriTiling.window r).filter (fun c => ((m : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) =
        Finset.univ.image f := by
      apply Finset.ext; intro c; rw [hmem_iff, Finset.mem_image]
      constructor
      · intro hc
        obtain ⟨i, j, hi, rfl, hj, h1, h2⟩ := honly_brick c hc
        rcases (hj_cases j).mp hj with rfl | rfl
        · unfold brickX0 at h1; unfold brickX1 at h2; simp only [hjE_ev, ↓reduceIte] at h1 h2
          have : i = k - 1 ∨ i = k := by omega
          rcases this with rfl | rfl
          · exact ⟨0, Finset.mem_univ _, rfl⟩
          · exact ⟨1, Finset.mem_univ _, rfl⟩
        · unfold brickX0 at h1; unfold brickX1 at h2; simp only [hjO_od, ↓reduceIte] at h1 h2
          have : i = k - 1 := by split_ifs at h1 h2 <;> omega
          subst this; exact ⟨2, Finset.mem_univ _, rfl⟩
      · rintro ⟨a, _, rfl⟩
        fin_cases a
        · exact hbrick_mem (k - 1) jE (by omega) ((hj_cases jE).mpr (Or.inl rfl))
            (by unfold brickX0; simp [hjE_ev]; omega) (by unfold brickX1; simp [hjE_ev]; omega)
        · exact hbrick_mem k jE (by omega) ((hj_cases jE).mpr (Or.inl rfl))
            (by unfold brickX0; simp [hjE_ev]; omega) (by unfold brickX1; simp [hjE_ev]; omega)
        · exact hbrick_mem (k - 1) jO (by omega) ((hj_cases jO).mpr (Or.inr rfl))
            (by unfold brickX0; simp [hjO_od]; split_ifs <;> omega)
            (by unfold brickX1; simp [hjO_od]; split_ifs <;> omega)
    rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  · let k : ℤ := (m - 1) / 2
    let f : Fin 3 → UCell := ![
      .brick k jE (by omega),
      .brick (k - 1) jO (by omega),
      .brick k jO (by omega)
    ]
    have hfinj : Function.Injective f := by
      intro a b hab; fin_cases a <;> fin_cases b <;> (try rfl) <;>
        simp [f, jE, jO] at hab <;> (try split_ifs at hab) <;> omega
    have hset : (brickTriTiling.window r).filter (fun c => ((m : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) =
        Finset.univ.image f := by
      apply Finset.ext; intro c; rw [hmem_iff, Finset.mem_image]
      constructor
      · intro hc
        obtain ⟨i, j, hi, rfl, hj, h1, h2⟩ := honly_brick c hc
        rcases (hj_cases j).mp hj with rfl | rfl
        · unfold brickX0 at h1; unfold brickX1 at h2; simp only [hjE_ev, ↓reduceIte] at h1 h2
          have : i = k := by omega
          subst this; exact ⟨0, Finset.mem_univ _, rfl⟩
        · unfold brickX0 at h1; unfold brickX1 at h2; simp only [hjO_od, ↓reduceIte] at h1 h2
          have : i = k - 1 ∨ i = k := by split_ifs at h1 h2 <;> omega
          rcases this with rfl | rfl
          · exact ⟨1, Finset.mem_univ _, rfl⟩
          · exact ⟨2, Finset.mem_univ _, rfl⟩
      · rintro ⟨a, _, rfl⟩
        fin_cases a
        · exact hbrick_mem k jE (by omega) ((hj_cases jE).mpr (Or.inl rfl))
            (by unfold brickX0; simp [hjE_ev]; omega) (by unfold brickX1; simp [hjE_ev]; omega)
        · exact hbrick_mem (k - 1) jO (by omega) ((hj_cases jO).mpr (Or.inr rfl))
            (by unfold brickX0; simp [hjO_od]; split_ifs <;> omega)
            (by unfold brickX1; simp [hjO_od]; split_ifs <;> omega)
        · exact hbrick_mem k jO (by omega) ((hj_cases jO).mpr (Or.inr rfl))
            (by unfold brickX0; simp [hjO_od]; split_ifs <;> omega)
            (by unfold brickX1; simp [hjO_od]; split_ifs <;> omega)
    rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma brickTriTiling_valence_seam (r : ℕ) (n : ℤ)
    (hn1 : -(r : ℤ) ≤ 2 * n) (hn2 : 2 * n ≤ r) :
    ((brickTriTiling.window r).filter fun c => ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile c).region).card = 5 := by
  have hxw : ((0 : ℝ), (2 * n : ℝ)) ∈ windowBox r := by
    simp only [windowBox, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by exact_mod_cast (by omega : -(r : ℤ) ≤ 0), by exact_mod_cast hn1⟩,
           ⟨by exact_mod_cast (by omega : (0 : ℤ) ≤ r), by exact_mod_cast hn2⟩⟩
  have hmem_iff : ∀ c : UCell,
      c ∈ (brickTriTiling.window r).filter (fun c => ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) ↔
      ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile c).region := fun c =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨uTile_mem_window_of_pt h hxw, h⟩⟩
  let f : Fin 5 → UCell := ![
    .brick (-1) n (by omega),
    .brick (-1) (n - 1) (by omega),
    .triL 0 n (le_refl _),
    .triU 0 n (le_refl _),
    .triU 0 (n - 1) (le_refl _)
  ]
  have hfinj : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> (try rfl) <;> simp [f] at hab <;> omega
  have hset : (brickTriTiling.window r).filter (fun c => ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) =
      Finset.univ.image f := by
    apply Finset.ext; intro c
    rw [hmem_iff, Finset.mem_image]
    constructor
    · intro hc
      have hb := uTile_x_bounds c _ hc
      dsimp only at hb
      cases c with
      | brick i j hi =>
        have h1 : 0 ≤ brickX1 i j := by exact_mod_cast hb.2.1
        have h2 : 2 * j ≤ 2 * n := by exact_mod_cast hb.2.2.1
        have h3 : 2 * n ≤ 2 * j + 2 := by exact_mod_cast hb.2.2.2
        have hi1 : i = -1 := by unfold brickX1 at h1; split_ifs at h1 <;> omega
        subst hi1
        have hj : j = n ∨ j = n - 1 := by omega
        rcases hj with rfl | rfl
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
      | triL i j hi =>
        simp only [uTile, Set.mem_setOf_eq] at hc
        have hi0 : i = 0 := by
          have : 2 * i ≤ (0 : ℤ) := by exact_mod_cast hc.1
          omega
        subst hi0
        have hj : j = n := by
          push_cast at hc
          have h1 : 2 * j ≤ 2 * n := by exact_mod_cast hc.2.2.1
          have h2 : 2 * n ≤ 2 * j := by exact_mod_cast (by linarith [hc.2.2.2] : (2 * n : ℝ) ≤ 2 * j)
          omega
        subst hj; exact ⟨2, Finset.mem_univ _, rfl⟩
      | triU i j hi =>
        simp only [uTile, Set.mem_setOf_eq] at hc
        have hi0 : i = 0 := by
          have : 2 * i ≤ (0 : ℤ) := by exact_mod_cast hc.1
          omega
        subst hi0
        have hj : j = n ∨ j = n - 1 := by
          have h1 : 2 * n ≤ 2 * j + 2 := by exact_mod_cast hc.2.2.1
          have h2 : 2 * j ≤ 2 * n := by exact_mod_cast (by linarith [hc.2.2.2] : (2 * j : ℝ) ≤ 2 * n)
          omega
        rcases hj with rfl | rfl
        · exact ⟨3, Finset.mem_univ _, rfl⟩
        · exact ⟨4, Finset.mem_univ _, rfl⟩
    · rintro ⟨a, _, rfl⟩
      fin_cases a
      · change ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile (.brick (-1) n _)).region
        rw [brick_region_eq]; unfold brickX0 brickX1
        split_ifs <;> simp only [rectSet, Set.mem_prod, Set.mem_Icc] <;> push_cast <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · change ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile (.brick (-1) (n - 1) _)).region
        rw [brick_region_eq]; unfold brickX0 brickX1
        split_ifs <;> simp only [rectSet, Set.mem_prod, Set.mem_Icc] <;> push_cast <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · simp [f, uTile]
      · simp [f, uTile]
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma brickTriTiling_valence_right (r : ℕ) (k n : ℤ)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ r) (hn1 : -(r : ℤ) ≤ 2 * n) (hn2 : 2 * n ≤ r) :
    ((brickTriTiling.window r).filter fun c => ((2 * k : ℝ), (2 * n : ℝ)) ∈ (uTile c).region).card = 6 := by
  have hxw : ((2 * k : ℝ), (2 * n : ℝ)) ∈ windowBox r := by
    simp only [windowBox, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * k), by exact_mod_cast hn1⟩,
           ⟨by exact_mod_cast hk2, by exact_mod_cast hn2⟩⟩
  have hmem_iff : ∀ c : UCell,
      c ∈ (brickTriTiling.window r).filter (fun c => ((2 * k : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) ↔
      ((2 * k : ℝ), (2 * n : ℝ)) ∈ (uTile c).region := fun c =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨uTile_mem_window_of_pt h hxw, h⟩⟩
  let f : Fin 6 → UCell := ![
    .triL k n (by omega),
    .triU k n (by omega),
    .triL (k - 1) (n - 1) (by omega),
    .triU (k - 1) (n - 1) (by omega),
    .triL (k - 1) n (by omega),
    .triU k (n - 1) (by omega)
  ]
  have hfinj : Function.Injective f := by
    intro a b hab; fin_cases a <;> fin_cases b <;> (try rfl) <;> simp [f] at hab <;> omega
  have hset : (brickTriTiling.window r).filter (fun c => ((2 * k : ℝ), (2 * n : ℝ)) ∈ (uTile c).region) =
      Finset.univ.image f := by
    apply Finset.ext; intro c
    rw [hmem_iff, Finset.mem_image]
    constructor
    · intro hc
      have hb := uTile_x_bounds c _ hc
      dsimp only at hb
      cases c with
      | brick i j hi =>
        have hbr := brick_bounds i j hi
        have h1 : (brickX1 i j : ℝ) ≤ 0 := by exact_mod_cast hbr.2.1
        have h2 : (2 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : (2 : ℤ) ≤ 2 * k)
        linarith [hb.2.1, h1, h2]
      | triL i j hi =>
        simp only [uTile, Set.mem_setOf_eq] at hc
        have hi1 : 2 * i ≤ 2 * k := by exact_mod_cast (by linarith [hc.1] : (2 * i : ℝ) ≤ 2 * k)
        have hi2 : 2 * k ≤ 2 * i + 2 := by exact_mod_cast (by linarith [hc.2.1] : (2 * k : ℝ) ≤ 2 * i + 2)
        have hj1 : 2 * j ≤ 2 * n := by exact_mod_cast (by linarith [hc.2.2.1] : (2 * j : ℝ) ≤ 2 * n)
        have hj2 : 2 * n - 2 * j ≤ 2 * k - 2 * i := by exact_mod_cast (by linarith [hc.2.2.2] : (2 * n - 2 * j : ℝ) ≤ 2 * k - 2 * i)
        have hcase : (i = k ∧ j = n) ∨ (i = k - 1 ∧ j = n - 1) ∨ (i = k - 1 ∧ j = n) := by omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
        · exact ⟨4, Finset.mem_univ _, rfl⟩
      | triU i j hi =>
        simp only [uTile, Set.mem_setOf_eq] at hc
        have hi1 : 2 * i ≤ 2 * k := by exact_mod_cast (by linarith [hc.1] : (2 * i : ℝ) ≤ 2 * k)
        have hi2 : 2 * k ≤ 2 * i + 2 := by exact_mod_cast (by linarith [hc.2.1] : (2 * k : ℝ) ≤ 2 * i + 2)
        have hj2 : 2 * n ≤ 2 * j + 2 := by exact_mod_cast (by linarith [hc.2.2.1] : (2 * n : ℝ) ≤ 2 * j + 2)
        have hj1 : 2 * k - 2 * i ≤ 2 * n - 2 * j := by exact_mod_cast (by linarith [hc.2.2.2] : (2 * k - 2 * i : ℝ) ≤ 2 * n - 2 * j)
        have hcase : (i = k ∧ j = n) ∨ (i = k - 1 ∧ j = n - 1) ∨ (i = k ∧ j = n - 1) := by omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
        · exact ⟨5, Finset.mem_univ _, rfl⟩
    · rintro ⟨a, _, rfl⟩
      fin_cases a
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · simp only [f, uTile, Set.mem_setOf_eq]; push_cast; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma brickTriTiling_cornerMean_bound (r : ℕ) (hr : 0 < r) :
    |(brickTriTiling.cornerMean r : ℝ) - 4| ≤ 1 / (r : ℝ) := by
  unfold PlaneTiling.cornerMean
  dsimp only
  set cells := brickTriTiling.window r
  set corners := (cells.biUnion (fun i => Finset.univ.image (brickTriTiling.tile i).polygon.vertices)).filter
    (fun x => x ∈ windowBox r)
  let Y : Finset ℤ := Finset.Icc (-((r : ℤ) / 2)) ((r : ℤ) / 2)
  let XL : Finset ℤ := Finset.Icc (-(r : ℤ)) (-1)
  let XR : Finset ℤ := Finset.Icc (1 : ℤ) ((r : ℤ) / 2)
  let ptL : ℤ × ℤ → Plane := fun p => ((p.1 : ℝ), (2 * p.2 : ℝ))
  let ptS : ℤ → Plane := fun n => ((0 : ℝ), (2 * n : ℝ))
  let ptR : ℤ × ℤ → Plane := fun p => ((2 * p.1 : ℝ), (2 * p.2 : ℝ))
  let CL : Finset Plane := (XL ×ˢ Y).image ptL
  let CS : Finset Plane := Y.image ptS
  let CR : Finset Plane := (XR ×ˢ Y).image ptR
  have hptL_inj : Function.Injective ptL := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
    have h1 : (a1 : ℝ) = a2 := (Prod.mk.inj h).1
    have h2 : (2 * b1 : ℝ) = 2 * b2 := (Prod.mk.inj h).2
    have h2' : (b1 : ℝ) = b2 := by linarith
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2')
  have hptS_inj : Function.Injective ptS := fun b1 b2 h => by
    have h2 : (2 * b1 : ℝ) = 2 * b2 := (Prod.mk.inj h).2
    have h2' : (b1 : ℝ) = b2 := by linarith
    exact_mod_cast h2'
  have hptR_inj : Function.Injective ptR := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
    have h1 : (2 * a1 : ℝ) = 2 * a2 := (Prod.mk.inj h).1
    have h2 : (2 * b1 : ℝ) = 2 * b2 := (Prod.mk.inj h).2
    have h1' : (a1 : ℝ) = a2 := by linarith
    have h2' : (b1 : ℝ) = b2 := by linarith
    exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')
  have hdisj_LS : Disjoint CL CS := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨⟨m, n1⟩, hm, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨n2, _, h2⟩ := Finset.mem_image.mp h2
    have hm2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).2
    have : (m : ℝ) = 0 := (Prod.mk.inj h2).1.symm
    have : m = 0 := by exact_mod_cast this
    omega
  have hdisj_LR : Disjoint CL CR := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨⟨m, n1⟩, hm, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨k, n2⟩, hk, h2⟩ := Finset.mem_image.mp h2
    have hm2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).2
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hk).1).1
    have : (m : ℝ) = 2 * k := (Prod.mk.inj h2).1.symm
    have : m = 2 * k := by exact_mod_cast this
    omega
  have hdisj_SR : Disjoint CS CR := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨n1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨k, n2⟩, hk, h2⟩ := Finset.mem_image.mp h2
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hk).1).1
    have : (0 : ℝ) = 2 * k := (Prod.mk.inj h2).1.symm
    have : (0 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hcorners_eq : corners = (CL ∪ CS) ∪ CR := by
    apply Finset.ext; intro x
    simp only [corners, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_union]
    constructor
    · rintro ⟨⟨c, _, a, rfl⟩, hxw⟩
      simp only [windowBox, Set.mem_Icc, Prod.le_def] at hxw
      cases c with
      | brick i j hi =>
        obtain ⟨m, n, hm0, hveq⟩ := uTile_brick_vertex_le i j hi a
        have hxw' : (-(r : ℝ) ≤ (m : ℝ) ∧ -(r : ℝ) ≤ (2 * n : ℝ)) ∧ ((m : ℝ) ≤ r ∧ (2 * n : ℝ) ≤ r) := by
          simpa [brickTriTiling, hveq] using hxw
        have hm1 : -(r : ℤ) ≤ m := by exact_mod_cast hxw'.1.1
        have hn1 : -(r : ℤ) ≤ 2 * n := by exact_mod_cast hxw'.1.2
        have hn2 : 2 * n ≤ r := by exact_mod_cast hxw'.2.2
        have hnY : n ∈ Y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        change ((uTile (.brick i j hi)).polygon.vertices a ∈ CL ∨
          (uTile (.brick i j hi)).polygon.vertices a ∈ CS) ∨
          (uTile (.brick i j hi)).polygon.vertices a ∈ CR
        rw [hveq]
        by_cases hm0eq : m = 0
        · subst hm0eq; left; right; exact Finset.mem_image.mpr ⟨n, hnY, by simp [ptS]⟩
        · left; left; exact Finset.mem_image.mpr ⟨(m, n), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hnY⟩, rfl⟩
      | triL i j hi =>
        obtain ⟨k, n, hk0, hveq⟩ := uTile_tri_vertex_even (.triL i j hi) (fun _ _ _ h => by cases h) a
        have hxw' : (-(r : ℝ) ≤ (2 * k : ℝ) ∧ -(r : ℝ) ≤ (2 * n : ℝ)) ∧ ((2 * k : ℝ) ≤ r ∧ (2 * n : ℝ) ≤ r) := by
          simpa [brickTriTiling, hveq] using hxw
        have hk2 : 2 * k ≤ r := by exact_mod_cast hxw'.2.1
        have hn1 : -(r : ℤ) ≤ 2 * n := by exact_mod_cast hxw'.1.2
        have hn2 : 2 * n ≤ r := by exact_mod_cast hxw'.2.2
        have hnY : n ∈ Y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        change ((uTile (.triL i j hi)).polygon.vertices a ∈ CL ∨
          (uTile (.triL i j hi)).polygon.vertices a ∈ CS) ∨
          (uTile (.triL i j hi)).polygon.vertices a ∈ CR
        rw [hveq]
        by_cases hk0eq : k = 0
        · subst hk0eq; left; right; exact Finset.mem_image.mpr ⟨n, hnY, by simp [ptS]⟩
        · right; exact Finset.mem_image.mpr ⟨(k, n), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnY⟩, rfl⟩
      | triU i j hi =>
        obtain ⟨k, n, hk0, hveq⟩ := uTile_tri_vertex_even (.triU i j hi) (fun _ _ _ h => by cases h) a
        have hxw' : (-(r : ℝ) ≤ (2 * k : ℝ) ∧ -(r : ℝ) ≤ (2 * n : ℝ)) ∧ ((2 * k : ℝ) ≤ r ∧ (2 * n : ℝ) ≤ r) := by
          simpa [brickTriTiling, hveq] using hxw
        have hk2 : 2 * k ≤ r := by exact_mod_cast hxw'.2.1
        have hn1 : -(r : ℤ) ≤ 2 * n := by exact_mod_cast hxw'.1.2
        have hn2 : 2 * n ≤ r := by exact_mod_cast hxw'.2.2
        have hnY : n ∈ Y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        change ((uTile (.triU i j hi)).polygon.vertices a ∈ CL ∨
          (uTile (.triU i j hi)).polygon.vertices a ∈ CS) ∨
          (uTile (.triU i j hi)).polygon.vertices a ∈ CR
        rw [hveq]
        by_cases hk0eq : k = 0
        · subst hk0eq; left; right; exact Finset.mem_image.mpr ⟨n, hnY, by simp [ptS]⟩
        · right; exact Finset.mem_image.mpr ⟨(k, n), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnY⟩, rfl⟩
    · intro hx
      rcases hx with (hL | hS) | hR
      · obtain ⟨⟨m, n⟩, hp, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
        obtain ⟨c, hc, a, ha⟩ := brick_corner_exists r m n hm1 hm2 (by omega) (by omega)
        exact ⟨⟨c, hc, a, ha⟩, by
          simp only [windowBox, Set.mem_Icc, Prod.le_def, ptL]
          exact ⟨⟨by exact_mod_cast hm1, by exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * n)⟩,
                 ⟨by exact_mod_cast (by omega : m ≤ r), by exact_mod_cast (by omega : 2 * n ≤ r)⟩⟩⟩
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
        have hxw : ptS n ∈ windowBox r := by
          simp only [windowBox, Set.mem_Icc, Prod.le_def, ptS]
          exact ⟨⟨by exact_mod_cast (by omega : -(r : ℤ) ≤ 0), by exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * n)⟩,
                 ⟨by exact_mod_cast (by omega : (0 : ℤ) ≤ r), by exact_mod_cast (by omega : 2 * n ≤ r)⟩⟩
        have hmem_u : ptS n ∈ (uTile (.triU 0 n (le_refl _))).region := by
          simp only [ptS, uTile, Set.mem_setOf_eq]; push_cast
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hv_u : (uTile (.triU 0 n (le_refl _))).polygon.vertices ⟨0, by simp [uTile]⟩ = ptS n := by
          simp [ptS, uTile]
        exact ⟨⟨UCell.triU 0 n (le_refl _), uTile_mem_window_of_pt hmem_u hxw,
          ⟨0, by simp [brickTriTiling, uTile]⟩, hv_u⟩, hxw⟩
      · obtain ⟨⟨k, n⟩, hp, rfl⟩ := Finset.mem_image.mp hR
        obtain ⟨hk, hn⟩ := Finset.mem_product.mp hp
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
        have hxw : ptR (k, n) ∈ windowBox r := by
          simp only [windowBox, Set.mem_Icc, Prod.le_def, ptR]
          exact ⟨⟨by exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * k), by exact_mod_cast (by omega : -(r : ℤ) ≤ 2 * n)⟩,
                 ⟨by exact_mod_cast (by omega : 2 * k ≤ r), by exact_mod_cast (by omega : 2 * n ≤ r)⟩⟩
        have hmem_tri : ptR (k, n) ∈ (uTile (.triL (k - 1) n (by omega))).region := by
          simp only [ptR, uTile, Set.mem_setOf_eq]; push_cast
          exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
        have hv_tri : (uTile (.triL (k - 1) n (by omega))).polygon.vertices ⟨1, by simp [uTile]⟩ = ptR (k, n) := by
          simp only [ptR, uTile]; apply Prod.ext <;> (push_cast; ring)
        exact ⟨⟨UCell.triL (k - 1) n (by omega), uTile_mem_window_of_pt hmem_tri hxw,
          ⟨1, by simp [brickTriTiling, uTile]⟩, hv_tri⟩, hxw⟩
  have hcardL : CL.card = r * Y.card := by
    rw [Finset.card_image_of_injective _ hptL_inj, Finset.card_product, Int.card_Icc]
    have : ((-1 : ℤ) + 1 - -(r : ℤ)).toNat = r := by omega
    rw [this]
  have hcardS : CS.card = Y.card := Finset.card_image_of_injective _ hptS_inj
  have hcardR : CR.card = (r / 2) * Y.card := by
    rw [Finset.card_image_of_injective _ hptR_inj, Finset.card_product, Int.card_Icc]
    have : (((r : ℤ) / 2) + 1 - 1).toNat = r / 2 := by omega
    rw [this]
  have hYpos : (0 : ℝ) < Y.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hdisj_LSR : Disjoint (CL ∪ CS) CR := Finset.disjoint_union_left.mpr ⟨hdisj_LR, hdisj_SR⟩
  have hcardC : corners.card = (r + r / 2 + 1) * Y.card := by
    rw [hcorners_eq, Finset.card_union_of_disjoint hdisj_LSR, Finset.card_union_of_disjoint hdisj_LS,
      hcardL, hcardS, hcardR]; ring
  have hsumL : (∑ x ∈ CL, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ)) =
      3 * CL.card := by
    have hval : ∀ x ∈ CL, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ) = 3 := by
      intro x hx; obtain ⟨⟨m, n⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hc := brickTriTiling_valence_left r m n hm1 hm2 (by omega) (by omega)
      change ((((brickTriTiling.window r).filter fun i => ((m : ℝ), (2 * n : ℝ)) ∈ (uTile i).region).card : ℕ) : ℚ) = 3
      exact_mod_cast hc
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsumS : (∑ x ∈ CS, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ)) =
      5 * CS.card := by
    have hval : ∀ x ∈ CS, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ) = 5 := by
      intro x hx; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hc := brickTriTiling_valence_seam r n (by omega) (by omega)
      change ((((brickTriTiling.window r).filter fun i => ((0 : ℝ), (2 * n : ℝ)) ∈ (uTile i).region).card : ℕ) : ℚ) = 5
      exact_mod_cast hc
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsumR : (∑ x ∈ CR, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ)) =
      6 * CR.card := by
    have hval : ∀ x ∈ CR, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ) = 6 := by
      intro x hx; obtain ⟨⟨k, n⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk, hn⟩ := Finset.mem_product.mp hp
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hc := brickTriTiling_valence_right r k n hk1 (by omega) (by omega) (by omega)
      change ((((brickTriTiling.window r).filter fun i => ((2 * k : ℝ), (2 * n : ℝ)) ∈ (uTile i).region).card : ℕ) : ℚ) = 6
      exact_mod_cast hc
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsumC : (∑ x ∈ corners, (((cells.filter fun i => x ∈ (brickTriTiling.tile i).region).card : ℕ) : ℚ)) =
      ((3 * r + 6 * (r / 2) + 5 : ℕ) : ℚ) * Y.card := by
    rw [hcorners_eq, Finset.sum_union hdisj_LSR, Finset.sum_union hdisj_LS,
      hsumL, hsumS, hsumR, hcardL, hcardS, hcardR]
    push_cast; ring
  rw [hsumC, hcardC]
  push_cast
  have hden : (0 : ℝ) < (r : ℝ) + (r / 2 : ℕ) + 1 := by positivity
  have hsimp : ((3 * (r : ℝ) + 6 * ((r / 2 : ℕ) : ℝ) + 5) * (Y.card : ℝ)) /
      (((r : ℝ) + ((r / 2 : ℕ) : ℝ) + 1) * (Y.card : ℝ)) - 4 =
      (2 * ((r / 2 : ℕ) : ℝ) + 1 - (r : ℝ)) / ((r : ℝ) + ((r / 2 : ℕ) : ℝ) + 1) := by
    field_simp [hYpos.ne', hden.ne']; ring
  rw [hsimp, abs_div, abs_of_pos hden]
  have hnum0 : (0 : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 - (r : ℝ) := by
    have : r ≤ 2 * (r / 2) + 1 := by omega
    have : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hnum1 : 2 * ((r / 2 : ℕ) : ℝ) + 1 - (r : ℝ) ≤ 1 := by
    have : 2 * (r / 2) ≤ r := by omega
    have : 2 * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
    linarith
  rw [abs_of_nonneg hnum0]
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_le_div_iff₀ hden hrp]
  nlinarith only [hnum1, hrp, show (0 : ℝ) ≤ ((r / 2 : ℕ) : ℝ) by positivity]

private lemma brickTriTiling_hasCornerMean : HasCornerMean brickTriTiling 4 := by
  refine tendsto_of_approx (fun _ => 0) (fun _ => 1) 1 tendsto_const_nhds (fun _ _ => by norm_num) ?_
  intro _ _ r hr
  simpa using brickTriTiling_cornerMean_bound r hr

/-! ### Part 2: `brickTriTiling_hasMean` (`aBrick R`, `aTri R`, `|G2| = 2*|G1|` exact weight cancellation) -/

private lemma brickX0_of_le_neg_two {a b : ℤ} (ha : a ≤ -2) :
    brickX0 a b = if b % 2 = 0 then 2 * a else 2 * a + 1 := by
  unfold brickX0; split_ifs <;> omega

private lemma brickX1_of_le_neg_two {a b : ℤ} (ha : a ≤ -2) :
    brickX1 a b = if b % 2 = 0 then 2 * a + 2 else 2 * a + 3 := by
  unfold brickX1; split_ifs <;> omega

private lemma brick_shift_adj (a1 b1 a2 b2 i j i0 : ℤ)
    (ha1 : a1 ≤ -2) (ha2 : a2 ≤ -2)
    (hb1 : i0 + (a1 - i + (if j % 2 = 0 then 0 else if b1 % 2 = 0 then -1 else 0)) ≤ -2)
    (hb2 : i0 + (a2 - i + (if j % 2 = 0 then 0 else if b2 % 2 = 0 then -1 else 0)) ≤ -2) :
    ((b1 = b2 ∧ (a1 = a2 + 1 ∨ a2 = a1 + 1)) ∨
     ((b1 = b2 + 1 ∨ b2 = b1 + 1) ∧ brickX0 a1 b1 < brickX1 a2 b2 ∧ brickX0 a2 b2 < brickX1 a1 b1)) ↔
    ((b1 - j = b2 - j ∧
      (i0 + (a1 - i + (if j % 2 = 0 then 0 else if b1 % 2 = 0 then -1 else 0)) =
       i0 + (a2 - i + (if j % 2 = 0 then 0 else if b2 % 2 = 0 then -1 else 0)) + 1 ∨
       i0 + (a2 - i + (if j % 2 = 0 then 0 else if b2 % 2 = 0 then -1 else 0)) =
       i0 + (a1 - i + (if j % 2 = 0 then 0 else if b1 % 2 = 0 then -1 else 0)) + 1)) ∨
     ((b1 - j = b2 - j + 1 ∨ b2 - j = b1 - j + 1) ∧
      brickX0 (i0 + (a1 - i + (if j % 2 = 0 then 0 else if b1 % 2 = 0 then -1 else 0))) (b1 - j) <
        brickX1 (i0 + (a2 - i + (if j % 2 = 0 then 0 else if b2 % 2 = 0 then -1 else 0))) (b2 - j) ∧
      brickX0 (i0 + (a2 - i + (if j % 2 = 0 then 0 else if b2 % 2 = 0 then -1 else 0))) (b2 - j) <
        brickX1 (i0 + (a1 - i + (if j % 2 = 0 then 0 else if b1 % 2 = 0 then -1 else 0))) (b1 - j))) := by
  rw [brickX0_of_le_neg_two ha1, brickX1_of_le_neg_two ha2,
      brickX0_of_le_neg_two ha2, brickX1_of_le_neg_two ha1,
      brickX0_of_le_neg_two hb1, brickX1_of_le_neg_two hb2,
      brickX0_of_le_neg_two hb2, brickX1_of_le_neg_two hb1]
  by_cases hj : j % 2 = 0 <;> by_cases h1 : b1 % 2 = 0 <;> by_cases h2 : b2 % 2 = 0 <;>
    (simp only [hj, h1, h2, ↓reduceIte]; split_ifs <;> omega)

private lemma brick_walk_stay_aux {u w : UCell} (p : brickTriTiling.dual.Walk u w) :
    ∀ (i j : ℤ) (hi : i < 0), u = .brick i j hi → i + p.length ≤ -2 →
      ∃ a b ha, w = .brick a b ha ∧ |a - i| ≤ p.length ∧ |b - j| ≤ p.length := by
  induction p with
  | nil =>
    intro i j hi hu _; cases hu; exact ⟨i, j, hi, rfl, by simp, by simp⟩
  | @cons u v z huv rest ih =>
    intro i j hi hu hsep
    subst hu
    have hlen : (SimpleGraph.Walk.cons huv rest).length = rest.length + 1 := rfl
    change i + ((rest.length + 1 : ℕ) : ℤ) ≤ -2 at hsep
    have hi2 : i ≤ -2 := by omega
    cases v with
    | triL _ _ _ => exact absurd huv (brick_not_adj_tri (Or.inl hi2)).1
    | triU _ _ _ => exact absurd huv (brick_not_adj_tri (Or.inl hi2)).2
    | brick a1 b1 ha1 =>
      have hstep : |a1 - i| ≤ 1 ∧ |b1 - j| ≤ 1 := by
        have hm := (brickRel_mem_iff hi2 (by omega)).mp (brick_adj_iff_rel.mp huv)
        dsimp only at hm
        have hoff : (if j % 2 = 0 then (-1 : ℤ) else 0) = -1 ∨ (if j % 2 = 0 then (-1 : ℤ) else 0) = 0 := by
          split_ifs <;> omega
        rcases hm with h | h | h | h | h | h <;>
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
          constructor <;> rw [abs_le] <;> omega
      have hsep1 : a1 + rest.length ≤ -2 := by
        simp only [abs_le] at hstep; omega
      obtain ⟨a, b, ha, hw, hda, hdb⟩ := ih a1 b1 ha1 rfl hsep1
      refine ⟨a, b, ha, hw, ?_, ?_⟩
      · have hs := abs_le.mp hstep.1; have hd := abs_le.mp hda
        have hd1 : -(rest.length : ℤ) ≤ a - a1 := hd.1
        have hd2 : a - a1 ≤ (rest.length : ℤ) := hd.2
        exact (abs_le.mpr ⟨by linarith [hs.1, hd1], by linarith [hs.2, hd2]⟩ :
          |a - i| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)
      · have hs := abs_le.mp hstep.2; have hd := abs_le.mp hdb
        have hd1 : -(rest.length : ℤ) ≤ b - b1 := hd.1
        have hd2 : b - b1 ≤ (rest.length : ℤ) := hd.2
        exact (abs_le.mpr ⟨by linarith [hs.1, hd1], by linarith [hs.2, hd2]⟩ :
          |b - j| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)

private lemma tri_walk_stay_aux {u w : UCell} (p : brickTriTiling.dual.Walk u w) :
    ∀ (i j : ℤ) (hi : 0 ≤ i), (u = .triL i j hi ∨ u = .triU i j hi) → (p.length : ℤ) + 1 ≤ i →
      ∃ a b ha, (w = .triL a b ha ∨ w = .triU a b ha) ∧ |a - i| ≤ p.length ∧ |b - j| ≤ p.length := by
  induction p with
  | nil =>
    intro i j hi hu _; exact ⟨i, j, hi, hu, by simp, by simp⟩
  | @cons u v z huv rest ih =>
    intro i j hi hu hsep
    have hlen : (SimpleGraph.Walk.cons huv rest).length = rest.length + 1 := rfl
    change ((rest.length + 1 : ℕ) : ℤ) + 1 ≤ i at hsep
    have hi1 : 1 ≤ i := by omega
    cases v with
    | brick _ _ _ =>
      rcases hu with rfl | rfl
      · exact absurd huv.symm (brick_not_adj_tri (Or.inr hi1)).1
      · exact absurd huv.symm (brick_not_adj_tri (Or.inr hi1)).2
    | triL a1 b1 ha1 =>
      have hstep : |a1 - i| ≤ 1 ∧ |b1 - j| ≤ 1 := by
        rcases hu with rfl | rfl
        · exact absurd huv tri_adj_triL_triL
        · have hrel := triL_adj_triU_iff.mp huv.symm
          constructor <;> rw [abs_le] <;> rcases hrel with _ | _ | _ <;> omega
      have hsep1 : (rest.length : ℤ) + 1 ≤ a1 := by
        simp only [abs_le] at hstep; omega
      obtain ⟨a, b, ha, hw, hda, hdb⟩ := ih a1 b1 ha1 (Or.inl rfl) hsep1
      refine ⟨a, b, ha, hw, ?_, ?_⟩
      · have hs := abs_le.mp hstep.1; have hd := abs_le.mp hda
        have hd1 : -(rest.length : ℤ) ≤ a - a1 := hd.1
        have hd2 : a - a1 ≤ (rest.length : ℤ) := hd.2
        exact (abs_le.mpr ⟨by linarith [hs.1, hd1], by linarith [hs.2, hd2]⟩ :
          |a - i| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)
      · have hs := abs_le.mp hstep.2; have hd := abs_le.mp hdb
        have hd1 : -(rest.length : ℤ) ≤ b - b1 := hd.1
        have hd2 : b - b1 ≤ (rest.length : ℤ) := hd.2
        exact (abs_le.mpr ⟨by linarith [hs.1, hd1], by linarith [hs.2, hd2]⟩ :
          |b - j| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)
    | triU a1 b1 ha1 =>
      have hstep : |a1 - i| ≤ 1 ∧ |b1 - j| ≤ 1 := by
        rcases hu with rfl | rfl
        · have hrel := triL_adj_triU_iff.mp huv
          constructor <;> rw [abs_le] <;> rcases hrel with _ | _ | _ <;> omega
        · exact absurd huv tri_adj_triU_triU
      have hsep1 : (rest.length : ℤ) + 1 ≤ a1 := by
        simp only [abs_le] at hstep; omega
      obtain ⟨a, b, ha, hw, hda, hdb⟩ := ih a1 b1 ha1 (Or.inr rfl) hsep1
      refine ⟨a, b, ha, hw, ?_, ?_⟩
      · have hs := abs_le.mp hstep.1; have hd := abs_le.mp hda
        have hd1 : -(rest.length : ℤ) ≤ a - a1 := hd.1
        have hd2 : a - a1 ≤ (rest.length : ℤ) := hd.2
        exact (abs_le.mpr ⟨by linarith [hs.1, hd1], by linarith [hs.2, hd2]⟩ :
          |a - i| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)
      · have hs := abs_le.mp hstep.2; have hd := abs_le.mp hdb
        have hd1 : -(rest.length : ℤ) ≤ b - b1 := hd.1
        have hd2 : b - b1 ≤ (rest.length : ℤ) := hd.2
        exact (abs_le.mpr ⟨by linarith [hs.1, hd1], by linarith [hs.2, hd2]⟩ :
          |b - j| ≤ (rest.length : ℤ) + 1).trans_eq (by change (rest.length : ℤ) + 1 = ((rest.length + 1 : ℕ) : ℤ); push_cast; rfl)

/-- Canonical `R`-ball truncation expectations for interior bricks and interior triangles. -/
private noncomputable def aBrick (R : ℕ) : ℝ :=
  colorExp 10000 (truncCluster (brickTriTiling.patch (4 * R + 20)) R
    ⟨.brick (-(R : ℤ) - 4) 0 (by omega),
      brick_mem_window (4 * R + 20) (-(R : ℤ) - 4) 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩)

private noncomputable def aTri (R : ℕ) : ℝ :=
  colorExp 10000 (truncCluster (brickTriTiling.patch (4 * R + 20)) R
    ⟨.triL ((R : ℤ) + 4) 0 (by omega),
      tri_mem_window (4 * R + 20) ((R : ℤ) + 4) 0 (by omega) false (by omega) (by omega) (by omega)⟩)

private lemma brickTriTiling_bulk_brick_trunc_eq (r R : ℕ) (hR : 0 < R) (i j : ℤ) (hi : i < 0)
    (h1 : -(r : ℤ) + 2 * R + 6 ≤ 2 * i) (h2 : i ≤ -(R : ℤ) - 4)
    (h3 : -(r : ℤ) + 2 * R + 6 ≤ 2 * j) (h4 : 2 * j + 2 * R + 8 ≤ r)
    (hv_mem : UCell.brick i j hi ∈ brickTriTiling.window r) :
    colorExp 10000 (truncCluster (brickTriTiling.patch r) R ⟨.brick i j hi, hv_mem⟩) = aBrick R := by
  unfold aBrick
  let i0 : ℤ := -(R : ℤ) - 4
  let r0 : ℕ := 4 * R + 20
  let v : ↥(brickTriTiling.window r) := ⟨.brick i j hi, hv_mem⟩
  let v0 : ↥(brickTriTiling.window r0) :=
    ⟨.brick i0 0 (by omega),
      brick_mem_window r0 i0 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  let dx : ℤ → ℤ → ℤ := fun a b => a - i + (if j % 2 = 0 then 0 else if b % 2 = 0 then -1 else 0)
  let B1' : Finset ↥(brickTriTiling.window r) := Finset.univ.filter fun w =>
    match w.1 with
    | .brick a b _ => |dx a b| ≤ (R : ℤ) + 1 ∧ |b - j| ≤ (R : ℤ)
    | _ => False
  let B2 : Finset ↥(brickTriTiling.window r0) := Finset.univ.filter fun w =>
    match w.1 with
    | .brick a b _ => |a - i0| ≤ (R : ℤ) + 1 ∧ |b| ≤ (R : ℤ)
    | _ => False
  have hB1 : ∀ w, (∃ p : (brickTriTiling.patch r).Walk v w, p.length < R) → w ∈ B1' := by
    rintro w ⟨p, hp⟩
    have hst := brick_walk_stay_aux (p.map ⟨Subtype.val, fun h => h⟩) i j hi rfl (by rw [SimpleGraph.Walk.length_map]; omega)
    simp only [SimpleGraph.Walk.length_map] at hst
    obtain ⟨a, b, ha, hw, hda, hdb⟩ := hst
    change w.1 = .brick a b ha at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hw]
    refine ⟨?_, by omega⟩
    dsimp only [dx]; simp only [abs_le] at hda ⊢; split_ifs <;> omega
  have hB2 : ∀ w, (∃ p : (brickTriTiling.patch r0).Walk v0 w, p.length < R) → w ∈ B2 := by
    rintro w ⟨p, hp⟩
    have hst := brick_walk_stay_aux (p.map ⟨Subtype.val, fun h => h⟩) i0 0 (by omega) rfl (by rw [SimpleGraph.Walk.length_map]; dsimp only [i0]; omega)
    simp only [SimpleGraph.Walk.length_map] at hst
    obtain ⟨a, b, ha, hw, hda, hdb⟩ := hst
    change w.1 = .brick a b ha at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hw]; simp only [sub_zero] at hdb
    exact ⟨by omega, by omega⟩
  have hto_neg : ∀ a b : ℤ, |dx a b| ≤ (R : ℤ) + 1 → i0 + dx a b < 0 := by
    intro a b hd; simp only [abs_le] at hd; dsimp only [i0]; omega
  have hinv_neg : ∀ a' b' : ℤ, |a' - i0| ≤ (R : ℤ) + 1 →
      a' - i0 + i + (if j % 2 = 0 then 0 else if b' % 2 = 0 then 0 else 1) < 0 := by
    intro a' b' hd; simp only [abs_le] at hd; split_ifs <;> omega
  let e : ↥B1' ≃ ↥B2 :=
    { toFun := fun ⟨w, hw⟩ =>
        match hwv : w.1 with
        | .brick a b ha =>
          have hp : |dx a b| ≤ (R : ℤ) + 1 ∧ |b - j| ≤ (R : ℤ) := by
            have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
          ⟨⟨.brick (i0 + dx a b) (b - j) (hto_neg a b hp.1),
            brick_mem_window r0 _ _ (hto_neg a b hp.1)
              (by simp only [abs_le] at hp; dsimp only [i0, r0]; omega)
              (by simp only [abs_le] at hp; dsimp only [i0]; omega)
              (by simp only [abs_le] at hp; dsimp only [r0]; omega)
              (by simp only [abs_le] at hp; dsimp only [r0]; omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1, hp.2⟩⟩
        | .triL _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
        | .triU _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
      invFun := fun ⟨w, hw⟩ =>
        match hwv : w.1 with
        | .brick a' b' ha' =>
          have hp : |a' - i0| ≤ (R : ℤ) + 1 ∧ |b'| ≤ (R : ℤ) := by
            have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
          let a := a' - i0 + i + (if j % 2 = 0 then 0 else if b' % 2 = 0 then 0 else 1)
          have hdx_eq : dx a (b' + j) = a' - i0 := by
            dsimp only [dx, a]; split_ifs <;> omega
          ⟨⟨.brick a (b' + j) (hinv_neg a' b' hp.1),
            brick_mem_window r _ _ (hinv_neg a' b' hp.1)
              (by simp only [abs_le] at hp; dsimp only [i0]; split_ifs <;> omega)
              (by simp only [abs_le] at hp; dsimp only [i0]; split_ifs <;> omega)
              (by simp only [abs_le] at hp; omega)
              (by simp only [abs_le] at hp; omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdx_eq]; exact hp.1, by simpa using hp.2⟩⟩
        | .triL _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
        | .triU _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
      left_inv := fun ⟨⟨w, hwm⟩, hw⟩ => by
        cases w with
        | brick a b ha =>
          apply Subtype.ext; apply Subtype.ext; dsimp only [dx]; split_ifs <;> (congr 1 <;> omega)
        | triL _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
        | triU _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
      right_inv := fun ⟨⟨w, hwm⟩, hw⟩ => by
        cases w with
        | brick a' b' ha' =>
          apply Subtype.ext; apply Subtype.ext; dsimp only [dx]; split_ifs <;> (congr 1 <;> omega)
        | triL _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
        | triU _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2 }
  refine colorExp_trunc_eq_of_ball_iso (brickTriTiling.patch r) (brickTriTiling.patch r0)
    10000 R v v0 B1' B2 hB1 hB2 e hR ?_ ?_
  · apply Subtype.ext; apply Subtype.ext
    dsimp only [e, Equiv.coe_fn_mk, v, v0, dx]; split_ifs <;> (congr 1 <;> omega)
  · rintro ⟨⟨x, hxm⟩, hx⟩ ⟨⟨y, hym⟩, hy⟩
    cases x with
    | triL _ _ _ => exfalso; exact (Finset.mem_filter.mp hx).2
    | triU _ _ _ => exfalso; exact (Finset.mem_filter.mp hx).2
    | brick a1 b1 ha1 =>
      cases y with
      | triL _ _ _ => exfalso; exact (Finset.mem_filter.mp hy).2
      | triU _ _ _ => exfalso; exact (Finset.mem_filter.mp hy).2
      | brick a2 b2 ha2 =>
        have hx' : |dx a1 b1| ≤ (R : ℤ) + 1 ∧ |b1 - j| ≤ (R : ℤ) := (Finset.mem_filter.mp hx).2
        have hy' : |dx a2 b2| ≤ (R : ℤ) + 1 ∧ |b2 - j| ≤ (R : ℤ) := (Finset.mem_filter.mp hy).2
        have ha1_le : a1 ≤ -2 := by simp only [abs_le] at hx'; dsimp only [dx] at hx'; split_ifs at hx' <;> omega
        have ha2_le : a2 ≤ -2 := by simp only [abs_le] at hy'; dsimp only [dx] at hy'; split_ifs at hy' <;> omega
        have hb1_le : i0 + dx a1 b1 ≤ -2 := by simp only [abs_le] at hx'; dsimp only [i0]; omega
        have hb2_le : i0 + dx a2 b2 ≤ -2 := by simp only [abs_le] at hy'; dsimp only [i0]; omega
        change brickTriTiling.dual.Adj (.brick a1 b1 ha1) (.brick a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.brick (i0 + dx a1 b1) (b1 - j) _) (.brick (i0 + dx a2 b2) (b2 - j) _)
        rw [brick_adj_brick, brick_adj_brick]
        exact brick_shift_adj a1 b1 a2 b2 i j i0 ha1_le ha2_le hb1_le hb2_le

private lemma brickTriTiling_bulk_tri_trunc_eq (r R : ℕ) (hR : 0 < R) (i j : ℤ) (hi : 0 ≤ i)
    (upper : Bool) (h1 : (R : ℤ) + 3 ≤ i) (h2 : 2 * i + 2 * R + 8 ≤ r)
    (h3 : -(r : ℤ) + 2 * R + 6 ≤ 2 * j) (h4 : 2 * j + 2 * R + 8 ≤ r)
    (hv_mem : (if upper then UCell.triU i j hi else UCell.triL i j hi) ∈ brickTriTiling.window r) :
    colorExp 10000 (truncCluster (brickTriTiling.patch r) R ⟨if upper then .triU i j hi else .triL i j hi, hv_mem⟩) =
      aTri R := by
  unfold aTri
  let i0 : ℤ := (R : ℤ) + 4
  let r0 : ℕ := 4 * R + 20
  let v : ↥(brickTriTiling.window r) := ⟨if upper then .triU i j hi else .triL i j hi, hv_mem⟩
  let v0 : ↥(brickTriTiling.window r0) :=
    ⟨.triL i0 0 (by omega),
      tri_mem_window r0 i0 0 (by omega) false (by omega) (by omega) (by omega)⟩
  let B1 : Finset ↥(brickTriTiling.window r) := Finset.univ.filter fun w =>
    match w.1 with
    | .triL a b _ => |a - i| ≤ (R : ℤ) ∧ |b - j| ≤ (R : ℤ)
    | .triU a b _ => |a - i| ≤ (R : ℤ) ∧ |b - j| ≤ (R : ℤ)
    | _ => False
  let B2 : Finset ↥(brickTriTiling.window r0) := Finset.univ.filter fun w =>
    match w.1 with
    | .triL a b _ => |a - i0| ≤ (R : ℤ) ∧ |b| ≤ (R : ℤ)
    | .triU a b _ => |a - i0| ≤ (R : ℤ) ∧ |b| ≤ (R : ℤ)
    | _ => False
  have hB1 : ∀ w, (∃ p : (brickTriTiling.patch r).Walk v w, p.length < R) → w ∈ B1 := by
    rintro w ⟨p, hp⟩
    have hvu : v.1 = .triL i j hi ∨ v.1 = .triU i j hi := by
      dsimp only [v]; cases upper
      · left; rfl
      · right; rfl
    have hst := tri_walk_stay_aux (p.map (⟨Subtype.val, fun h => h⟩ : brickTriTiling.patch r →g brickTriTiling.dual)) i j hi hvu (by rw [SimpleGraph.Walk.length_map]; omega)
    simp only [SimpleGraph.Walk.length_map] at hst
    obtain ⟨a, b, ha, hw, hda, hdb⟩ := hst
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hw with hw | hw
    · change w.1 = .triL a b ha at hw; rw [hw]; exact ⟨by omega, by omega⟩
    · change w.1 = .triU a b ha at hw; rw [hw]; exact ⟨by omega, by omega⟩
  have hB2 : ∀ w, (∃ p : (brickTriTiling.patch r0).Walk v0 w, p.length < R) → w ∈ B2 := by
    rintro w ⟨p, hp⟩
    have hst := tri_walk_stay_aux (p.map ⟨Subtype.val, fun h => h⟩) i0 0 (by omega) (Or.inl rfl)
      (by rw [SimpleGraph.Walk.length_map]; dsimp only [i0]; omega)
    simp only [SimpleGraph.Walk.length_map] at hst
    obtain ⟨a, b, ha, hw, hda, hdb⟩ := hst
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hw with hw | hw
    · change w.1 = .triL a b ha at hw; rw [hw]; simp only [sub_zero] at hdb; exact ⟨by omega, by omega⟩
    · change w.1 = .triU a b ha at hw; rw [hw]; simp only [sub_zero] at hdb; exact ⟨by omega, by omega⟩
  cases upper
  · let e : ↥B1 ≃ ↥B2 :=
      { toFun := fun ⟨w, hw⟩ =>
          match hwv : w.1 with
          | .triL a b ha =>
            have hp : |a - i| ≤ (R : ℤ) ∧ |b - j| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triL (a - i + i0) (b - j) (by simp only [abs_le] at hp; dsimp only [i0]; omega),
              tri_mem_window r0 _ _ (by simp only [abs_le] at hp; dsimp only [i0]; omega) false
                (by simp only [abs_le] at hp; dsimp only [i0, r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1, hp.2⟩⟩
          | .triU a b ha =>
            have hp : |a - i| ≤ (R : ℤ) ∧ |b - j| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triU (a - i + i0) (b - j) (by simp only [abs_le] at hp; dsimp only [i0]; omega),
              tri_mem_window r0 _ _ (by simp only [abs_le] at hp; dsimp only [i0]; omega) true
                (by simp only [abs_le] at hp; dsimp only [i0, r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1, hp.2⟩⟩
          | .brick _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
        invFun := fun ⟨w, hw⟩ =>
          match hwv : w.1 with
          | .triL a' b' ha' =>
            have hp : |a' - i0| ≤ (R : ℤ) ∧ |b'| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triL (a' - i0 + i) (b' + j) (by simp only [abs_le] at hp; omega),
              tri_mem_window r _ _ (by simp only [abs_le] at hp; omega) false
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1, by simpa using hp.2⟩⟩
          | .triU a' b' ha' =>
            have hp : |a' - i0| ≤ (R : ℤ) ∧ |b'| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triU (a' - i0 + i) (b' + j) (by simp only [abs_le] at hp; omega),
              tri_mem_window r _ _ (by simp only [abs_le] at hp; omega) true
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1, by simpa using hp.2⟩⟩
          | .brick _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
        left_inv := fun ⟨⟨w, _⟩, hw⟩ => by
          cases w with
          | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
          | triL a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega
          | triU a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega
        right_inv := fun ⟨⟨w, _⟩, hw⟩ => by
          cases w with
          | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
          | triL a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega
          | triU a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega }
    refine colorExp_trunc_eq_of_ball_iso (brickTriTiling.patch r) (brickTriTiling.patch r0)
      10000 R v v0 B1 B2 hB1 hB2 e hR
      (by
        apply Subtype.ext; apply Subtype.ext
        have hstep : ∀ (x : ↥B1), x.1.1 = .triL i j hi → (e x).1.1 = v0.1 := by
          rintro ⟨⟨w, hm⟩, hw⟩ hx
          cases w with
          | brick _ _ _ => cases hx
          | triU _ _ _ => cases hx
          | triL a b ha =>
            rcases UCell.triL.inj hx with ⟨rfl, rfl⟩
            change UCell.triL (a - a + i0) (b - b) _ = UCell.triL i0 0 _
            congr 1 <;> omega
        exact hstep ⟨v, hB1 v ⟨.nil, hR⟩⟩ rfl) ?_
    rintro ⟨⟨x, _⟩, hx⟩ ⟨⟨y, _⟩, hy⟩
    cases x with
    | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hx).2
    | triL a1 b1 ha1 =>
      cases y with
      | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hy).2
      | triL a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triL a1 b1 ha1) (.triL a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triL _ _ _) (.triL _ _ _)
        simp [tri_adj_triL_triL]
      | triU a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triL a1 b1 ha1) (.triU a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triL (a1 - i + i0) (b1 - j) _) (.triU (a2 - i + i0) (b2 - j) _)
        rw [triL_adj_triU_iff, triL_adj_triU_iff]; omega
    | triU a1 b1 ha1 =>
      cases y with
      | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hy).2
      | triU a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triU a1 b1 ha1) (.triU a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triU _ _ _) (.triU _ _ _)
        simp [tri_adj_triU_triU]
      | triL a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triU a1 b1 ha1) (.triL a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triU (a1 - i + i0) (b1 - j) _) (.triL (a2 - i + i0) (b2 - j) _)
        constructor
        · intro h; have h' := triL_adj_triU_iff.mp h.symm
          exact (triL_adj_triU_iff.mpr (by rcases h' with _ | _ | _ <;> omega)).symm
        · intro h; have h' := triL_adj_triU_iff.mp h.symm
          exact (triL_adj_triU_iff.mpr (by rcases h' with _ | _ | _ <;> omega)).symm
  · let e : ↥B1 ≃ ↥B2 :=
      { toFun := fun ⟨w, hw⟩ =>
          match hwv : w.1 with
          | .triL a b ha =>
            have hp : |a - i| ≤ (R : ℤ) ∧ |b - j| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triU (i + i0 - a) (j - b) (by simp only [abs_le] at hp; dsimp only [i0]; omega),
              tri_mem_window r0 _ _ (by simp only [abs_le] at hp; dsimp only [i0]; omega) true
                (by simp only [abs_le] at hp; dsimp only [i0, r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [abs_le] at hp ⊢; omega, by simp only [abs_le] at hp ⊢; omega⟩⟩
          | .triU a b ha =>
            have hp : |a - i| ≤ (R : ℤ) ∧ |b - j| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triL (i + i0 - a) (j - b) (by simp only [abs_le] at hp; dsimp only [i0]; omega),
              tri_mem_window r0 _ _ (by simp only [abs_le] at hp; dsimp only [i0]; omega) false
                (by simp only [abs_le] at hp; dsimp only [i0, r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)
                (by simp only [abs_le] at hp; dsimp only [r0]; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [abs_le] at hp ⊢; omega, by simp only [abs_le] at hp ⊢; omega⟩⟩
          | .brick _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
        invFun := fun ⟨w, hw⟩ =>
          match hwv : w.1 with
          | .triL a' b' ha' =>
            have hp : |a' - i0| ≤ (R : ℤ) ∧ |b'| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triU (i + i0 - a') (j - b') (by simp only [abs_le] at hp; omega),
              tri_mem_window r _ _ (by simp only [abs_le] at hp; omega) true
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [abs_le] at hp ⊢; omega, by simp only [abs_le] at hp ⊢; omega⟩⟩
          | .triU a' b' ha' =>
            have hp : |a' - i0| ≤ (R : ℤ) ∧ |b'| ≤ (R : ℤ) := by have := (Finset.mem_filter.mp hw).2; rwa [hwv] at this
            ⟨⟨.triL (i + i0 - a') (j - b') (by simp only [abs_le] at hp; omega),
              tri_mem_window r _ _ (by simp only [abs_le] at hp; omega) false
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)
                (by simp only [abs_le] at hp; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [abs_le] at hp ⊢; omega, by simp only [abs_le] at hp ⊢; omega⟩⟩
          | .brick _ _ _ => False.elim (by have := (Finset.mem_filter.mp hw).2; rw [hwv] at this; exact this)
        left_inv := fun ⟨⟨w, _⟩, hw⟩ => by
          cases w with
          | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
          | triL a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega
          | triU a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega
        right_inv := fun ⟨⟨w, _⟩, hw⟩ => by
          cases w with
          | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hw).2
          | triL a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega
          | triU a b ha => apply Subtype.ext; apply Subtype.ext; dsimp only [i0]; congr 1 <;> omega }
    refine colorExp_trunc_eq_of_ball_iso (brickTriTiling.patch r) (brickTriTiling.patch r0)
      10000 R v v0 B1 B2 hB1 hB2 e hR
      (by
        apply Subtype.ext; apply Subtype.ext
        have hstep : ∀ (x : ↥B1), x.1.1 = .triU i j hi → (e x).1.1 = v0.1 := by
          rintro ⟨⟨w, hm⟩, hw⟩ hx
          cases w with
          | brick _ _ _ => cases hx
          | triL _ _ _ => cases hx
          | triU a b ha =>
            rcases UCell.triU.inj hx with ⟨rfl, rfl⟩
            change UCell.triL (a + i0 - a) (b - b) _ = UCell.triL i0 0 _
            congr 1 <;> omega
        exact hstep ⟨v, hB1 v ⟨.nil, hR⟩⟩ rfl) ?_
    rintro ⟨⟨x, _⟩, hx⟩ ⟨⟨y, _⟩, hy⟩
    cases x with
    | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hx).2
    | triL a1 b1 ha1 =>
      cases y with
      | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hy).2
      | triL a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triL a1 b1 ha1) (.triL a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triU _ _ _) (.triU _ _ _)
        simp [tri_adj_triL_triL, tri_adj_triU_triU]
      | triU a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triL a1 b1 ha1) (.triU a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triU (i + i0 - a1) (j - b1) _) (.triL (i + i0 - a2) (j - b2) _)
        constructor
        · intro h; have h' := triL_adj_triU_iff.mp h
          exact (triL_adj_triU_iff.mpr (by rcases h' with _ | _ | _ <;> omega)).symm
        · intro h; have h' := triL_adj_triU_iff.mp h.symm
          exact triL_adj_triU_iff.mpr (by rcases h' with _ | _ | _ <;> omega)
    | triU a1 b1 ha1 =>
      cases y with
      | brick _ _ _ => exfalso; exact (Finset.mem_filter.mp hy).2
      | triU a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triU a1 b1 ha1) (.triU a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triL _ _ _) (.triL _ _ _)
        simp [tri_adj_triL_triL, tri_adj_triU_triU]
      | triL a2 b2 ha2 =>
        change brickTriTiling.dual.Adj (.triU a1 b1 ha1) (.triL a2 b2 ha2) ↔
          brickTriTiling.dual.Adj (.triL (i + i0 - a1) (j - b1) _) (.triU (i + i0 - a2) (j - b2) _)
        constructor
        · intro h; have h' := triL_adj_triU_iff.mp h.symm
          exact triL_adj_triU_iff.mpr (by rcases h' with _ | _ | _ <;> omega)
        · intro h; have h' := triL_adj_triU_iff.mp h
          exact (triL_adj_triU_iff.mpr (by rcases h' with _ | _ | _ <;> omega)).symm

private lemma aBrick_mono {R1 R2 : ℕ} (h1 : 0 < R1) (hle : R1 ≤ R2) : aBrick R1 ≤ aBrick R2 := by
  have heq : aBrick R1 = colorExp 10000 (truncCluster (brickTriTiling.patch (4 * R2 + 20)) R1
      ⟨.brick (-(R2 : ℤ) - 4) 0 (by omega),
        brick_mem_window (4 * R2 + 20) (-(R2 : ℤ) - 4) 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩) :=
    (brickTriTiling_bulk_brick_trunc_eq (4 * R2 + 20) R1 h1 (-(R2 : ℤ) - 4) 0 (by omega)
      (by omega) (by omega) (by omega) (by omega) _).symm
  rw [heq]; unfold aBrick
  apply colorExp_mono; intro c; apply Finset.sum_le_sum; intro w _
  unfold reachLT; split_ifs with ha hb
  · exact le_rfl
  · obtain ⟨p, hl, hp, hm⟩ := ha; exact absurd ⟨p, by omega, hp, hm⟩ hb
  · norm_num
  · exact le_rfl

private lemma aTri_mono {R1 R2 : ℕ} (h1 : 0 < R1) (hle : R1 ≤ R2) : aTri R1 ≤ aTri R2 := by
  have heq : aTri R1 = colorExp 10000 (truncCluster (brickTriTiling.patch (4 * R2 + 20)) R1
      ⟨.triL ((R2 : ℤ) + 4) 0 (by omega),
        tri_mem_window (4 * R2 + 20) ((R2 : ℤ) + 4) 0 (by omega) false (by omega) (by omega) (by omega)⟩) :=
    (brickTriTiling_bulk_tri_trunc_eq (4 * R2 + 20) R1 h1 ((R2 : ℤ) + 4) 0 (by omega) false
      (by omega) (by omega) (by omega) (by omega) _).symm
  rw [heq]; unfold aTri
  apply colorExp_mono; intro c; apply Finset.sum_le_sum; intro w _
  unfold reachLT; split_ifs with ha hb
  · exact le_rfl
  · obtain ⟨p, hl, hp, hm⟩ := ha; exact absurd ⟨p, by omega, hp, hm⟩ hb
  · norm_num
  · exact le_rfl

private lemma aBrick_le_two (R : ℕ) : aBrick R ≤ 2 := by
  let v0 : ↥(brickTriTiling.window (4 * R + 20)) :=
    ⟨.brick (-(R : ℤ) - 4) 0 (by omega),
      brick_mem_window (4 * R + 20) (-(R : ℤ) - 4) 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have h1 := colorExp_trunc_bounds (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
    (by norm_num : 6 < 10000) v0 R
  have h2 := colorExp_cells_le (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
    (by norm_num : 6 < 10000) v0
  have h3 : (1 : ℝ) / (1 - (6 : ℝ) / 10000) ≤ 2 := by norm_num
  unfold aBrick; linarith only [h1.1, h2, h3]

private lemma aTri_le_two (R : ℕ) : aTri R ≤ 2 := by
  let v0 : ↥(brickTriTiling.window (4 * R + 20)) :=
    ⟨.triL ((R : ℤ) + 4) 0 (by omega),
      tri_mem_window (4 * R + 20) ((R : ℤ) + 4) 0 (by omega) false (by omega) (by omega) (by omega)⟩
  have h1 := colorExp_trunc_bounds (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
    (by norm_num : 6 < 10000) v0 R
  have h2 := colorExp_cells_le (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
    (by norm_num : 6 < 10000) v0
  have h3 : (1 : ℝ) / (1 - (6 : ℝ) / 10000) ≤ 2 := by norm_num
  unfold aTri; linarith only [h1.1, h2, h3]

private noncomputable def L_Brick : ℝ := ⨆ R : ℕ, aBrick R
private noncomputable def L_Tri : ℝ := ⨆ R : ℕ, aTri R
private noncomputable def L_U : ℝ := (1 / 3 : ℝ) * L_Brick + (2 / 3 : ℝ) * L_Tri

private lemma aBrick_tendsto : Tendsto aBrick atTop (𝓝 L_Brick) := by
  have hbdd : BddAbove (range aBrick) := ⟨2, by rintro _ ⟨k, rfl⟩; exact aBrick_le_two k⟩
  have hbdd1 : BddAbove (range fun k => aBrick (k + 1)) := ⟨2, by rintro _ ⟨k, rfl⟩; exact aBrick_le_two (k + 1)⟩
  have hlim : Tendsto (fun R => aBrick (R + 1)) atTop (𝓝 (⨆ R : ℕ, aBrick (R + 1))) :=
    tendsto_atTop_ciSup (fun m n hmn => aBrick_mono (by omega) (by omega)) hbdd1
  have hsup : (⨆ R : ℕ, aBrick (R + 1)) = L_Brick := by
    apply le_antisymm
    · exact ciSup_le fun R => le_ciSup hbdd (R + 1)
    · refine ciSup_le fun R => ?_
      cases R with
      | zero =>
        have h0 : aBrick 0 = 0 := by unfold aBrick colorExp truncCluster reachLT; simp
        have h1 : 0 ≤ aBrick 1 := by
          unfold aBrick colorExp
          exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold reachLT; split_ifs <;> norm_num) (by positivity)
        rw [h0]; exact h1.trans (le_ciSup hbdd1 0)
      | succ n => exact le_ciSup hbdd1 n
  rw [← hsup]; exact (tendsto_add_atTop_iff_nat 1).mp hlim

private lemma aTri_tendsto : Tendsto aTri atTop (𝓝 L_Tri) := by
  have hbdd : BddAbove (range aTri) := ⟨2, by rintro _ ⟨k, rfl⟩; exact aTri_le_two k⟩
  have hbdd1 : BddAbove (range fun k => aTri (k + 1)) := ⟨2, by rintro _ ⟨k, rfl⟩; exact aTri_le_two (k + 1)⟩
  have hlim : Tendsto (fun R => aTri (R + 1)) atTop (𝓝 (⨆ R : ℕ, aTri (R + 1))) :=
    tendsto_atTop_ciSup (fun m n hmn => aTri_mono (by omega) (by omega)) hbdd1
  have hsup : (⨆ R : ℕ, aTri (R + 1)) = L_Tri := by
    apply le_antisymm
    · exact ciSup_le fun R => le_ciSup hbdd (R + 1)
    · refine ciSup_le fun R => ?_
      cases R with
      | zero =>
        have h0 : aTri 0 = 0 := by unfold aTri colorExp truncCluster reachLT; simp
        have h1 : 0 ≤ aTri 1 := by
          unfold aTri colorExp
          exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold reachLT; split_ifs <;> norm_num) (by positivity)
        rw [h0]; exact h1.trans (le_ciSup hbdd1 0)
      | succ n => exact le_ciSup hbdd1 n
  rw [← hsup]; exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-- 2-type average bound when `G2.card = 2 * G1.card`: weights `(1/3, 2/3)` cancel cleanly into `2 * M * |B| / |S|`! -/
private lemma avg_diff_bound_two {α : Type*} [DecidableEq α] (S G1 G2 : Finset α)
    (hG1S : G1 ⊆ S) (hG2S : G2 ⊆ S) (hdisj : Disjoint G1 G2) (h21 : G2.card = 2 * G1.card)
    (hS : S.Nonempty) (f : α → ℝ) (L1 L2 M : ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hfM : ∀ x ∈ S, f x ≤ M)
    (hL10 : 0 ≤ L1) (hL1M : L1 ≤ M) (hL20 : 0 ≤ L2) (hL2M : L2 ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hg1 : ∀ x ∈ G1, |f x - L1| ≤ ε) (hg2 : ∀ x ∈ G2, |f x - L2| ≤ ε) :
    |(∑ x ∈ S, f x) / S.card - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2)| ≤
      ε + 2 * M * ((S \ (G1 ∪ G2)).card : ℝ) / S.card := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hGS : G1 ∪ G2 ⊆ S := Finset.union_subset hG1S hG2S
  set B := S \ (G1 ∪ G2)
  have hScard_nat : S.card = G1.card + G2.card + B.card := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := G1 ∪ G2) (t := S))
    rw [Finset.union_sdiff_of_subset hGS, Finset.card_union_of_disjoint hdisj] at h1
    exact h1
  have hScard : (S.card : ℝ) = (G1.card : ℝ) + (G2.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hScard_nat
  have h21r : (G2.card : ℝ) = 2 * (G1.card : ℝ) := by exact_mod_cast h21
  have hsplit : (∑ x ∈ S, f x) / S.card - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2) =
      ((∑ x ∈ G1, (f x - L1)) + (∑ x ∈ G2, (f x - L2)) +
       (∑ x ∈ B, (f x - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2)))) / S.card := by
    have hsumS : ∑ x ∈ S, f x = (∑ x ∈ G1, f x) + (∑ x ∈ G2, f x) + (∑ x ∈ B, f x) := by
      have := Finset.sum_union (Finset.disjoint_sdiff (s := G1 ∪ G2) (t := S)) (f := f)
      rw [Finset.union_sdiff_of_subset hGS, Finset.sum_union hdisj] at this
      exact this
    rw [hsumS]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hSc.ne']
    rw [hScard, h21r]; ring
  rw [hsplit, abs_div, abs_of_pos hSc]
  have h1 : |∑ x ∈ G1, (f x - L1)| ≤ (G1.card : ℝ) * ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hg1).trans (by simp [Finset.sum_const, nsmul_eq_mul]))
  have h2 : |∑ x ∈ G2, (f x - L2)| ≤ (G2.card : ℝ) * ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hg2).trans (by simp [Finset.sum_const, nsmul_eq_mul]))
  have h3 : |∑ x ∈ B, (f x - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2))| ≤ (B.card : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ B, |f x - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2)|
        ≤ ∑ _x ∈ B, M := Finset.sum_le_sum fun x hx => by
          have hxS := (Finset.mem_sdiff.mp hx).1
          rw [abs_le]; constructor <;> linarith [hf0 x hxS, hfM x hxS]
      _ = (B.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  have htri : |(∑ x ∈ G1, (f x - L1)) + (∑ x ∈ G2, (f x - L2)) +
      (∑ x ∈ B, (f x - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2)))| ≤
      ((G1.card : ℝ) + (G2.card : ℝ)) * ε + (B.card : ℝ) * M := by
    have htri1 := abs_add_le ((∑ x ∈ G1, (f x - L1)) + (∑ x ∈ G2, (f x - L2)))
      (∑ x ∈ B, (f x - ((1 / 3 : ℝ) * L1 + (2 / 3 : ℝ) * L2)))
    have htri2 := abs_add_le (∑ x ∈ G1, (f x - L1)) (∑ x ∈ G2, (f x - L2))
    linarith only [htri1, htri2, h1, h2, h3]
  have hG_le : (G1.card : ℝ) + (G2.card : ℝ) ≤ (S.card : ℝ) := by
    have : (0 : ℝ) ≤ B.card := by positivity
    linarith only [hScard, this]
  have hM0 : 0 ≤ M := by linarith only [hL10, hL1M]
  have hnum : ((G1.card : ℝ) + (G2.card : ℝ)) * ε + (B.card : ℝ) * M ≤
      (S.card : ℝ) * ε + 2 * M * (B.card : ℝ) := by
    nlinarith only [hG_le, hε, hM0, show (0 : ℝ) ≤ B.card by positivity]
  calc _ ≤ ((S.card : ℝ) * ε + 2 * M * (B.card : ℝ)) / S.card :=
        div_le_div_of_nonneg_right (htri.trans hnum) hSc.le
    _ = ε + 2 * M * (B.card : ℝ) / S.card := by field_simp [hSc.ne']

/-- Zero-union, zero-`DecidableEq`-clash upper bound on `|(brickTriTiling.window r)|` via `card_le_card_of_injOn`. -/
private lemma brickTriTiling_window_card_le (r : ℕ) :
    (brickTriTiling.window r).card ≤ 3 * (r / 2 + 2) * (2 * (r / 2) + 4) := by
  let q : ℤ := (r : ℤ) / 2
  let I0 : Finset ℤ := Finset.Icc 0 (q + 1)
  let J0 : Finset ℤ := Finset.Icc (-q - 2) (q + 1)
  let T : Finset ((Fin 3 × ℤ) × ℤ) := ((Finset.univ : Finset (Fin 3)) ×ˢ I0) ×ˢ J0
  let enc : brickTriTiling.Cell → (Fin 3 × ℤ) × ℤ
    | .brick i j _ => ((0, i + q + 2), j)
    | .triL i j _ => ((1, i), j)
    | .triU i j _ => ((2, i), j)
  have henc_mem : Set.MapsTo enc (brickTriTiling.window r : Set brickTriTiling.Cell) (T : Set ((Fin 3 × ℤ) × ℤ)) := by
    intro c hc
    have hc' : ((uTile c).region ∩ windowBox r).Nonempty := by
      have hc1 : c ∈ (brickTriTiling.finiteWindows r).toFinset := Finset.mem_coe.mp hc
      exact (brickTriTiling.finiteWindows r).mem_toFinset.mp hc1
    obtain ⟨p, hp, hbw⟩ := hc'
    simp only [windowBox, Set.mem_Icc, Prod.le_def] at hbw
    have hb := uTile_x_bounds c p hp
    rw [Finset.mem_coe]
    cases c with
    | brick i j hi =>
      have hbr := brick_bounds i j hi
      have hi1 : -q - 2 ≤ i := by
        have h1 : (brickX1 i j : ℝ) ≤ 2 * i + 3 := by exact_mod_cast hbr.2.2.2
        have h2 : -(r : ℤ) - 3 ≤ 2 * i := by exact_mod_cast (by linarith [hbw.1.1, hb.2.1, h1] : -(r : ℝ) - 3 ≤ 2 * i)
        omega
      have hj1 : -q - 2 ≤ j := by
        have : -(r : ℤ) - 2 ≤ 2 * j := by exact_mod_cast (by linarith [hbw.1.2, hb.2.2.2] : -(r : ℝ) - 2 ≤ 2 * j)
        omega
      have hj2 : j ≤ q + 1 := by
        have : 2 * j ≤ (r : ℤ) := by exact_mod_cast (by linarith [hbw.2.2, hb.2.2.1] : (2 * j : ℝ) ≤ r)
        omega
      have hi0 : 0 ≤ i + q + 2 := by omega
      have hi2 : i + q + 2 ≤ q + 1 := by omega
      dsimp only [enc, T, I0, J0]
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hi0, hi2⟩⟩,
        Finset.mem_Icc.mpr ⟨hj1, hj2⟩⟩
    | triL i j hi =>
      have hi2 : i ≤ q + 1 := by
        have : 2 * i ≤ (r : ℤ) := by exact_mod_cast (by linarith [hbw.2.1, hb.1] : (2 * i : ℝ) ≤ r)
        omega
      have hj1 : -q - 2 ≤ j := by
        have : -(r : ℤ) - 2 ≤ 2 * j := by exact_mod_cast (by linarith [hbw.1.2, hb.2.2.2] : -(r : ℝ) - 2 ≤ 2 * j)
        omega
      have hj2 : j ≤ q + 1 := by
        have : 2 * j ≤ (r : ℤ) := by exact_mod_cast (by linarith [hbw.2.2, hb.2.2.1] : (2 * j : ℝ) ≤ r)
        omega
      dsimp only [enc]
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hi, hi2⟩⟩,
        Finset.mem_Icc.mpr ⟨hj1, hj2⟩⟩
    | triU i j hi =>
      have hi2 : i ≤ q + 1 := by
        have : 2 * i ≤ (r : ℤ) := by exact_mod_cast (by linarith [hbw.2.1, hb.1] : (2 * i : ℝ) ≤ r)
        omega
      have hj1 : -q - 2 ≤ j := by
        have : -(r : ℤ) - 2 ≤ 2 * j := by exact_mod_cast (by linarith [hbw.1.2, hb.2.2.2] : -(r : ℝ) - 2 ≤ 2 * j)
        omega
      have hj2 : j ≤ q + 1 := by
        have : 2 * j ≤ (r : ℤ) := by exact_mod_cast (by linarith [hbw.2.2, hb.2.2.1] : (2 * j : ℝ) ≤ r)
        omega
      dsimp only [enc]
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hi, hi2⟩⟩,
        Finset.mem_Icc.mpr ⟨hj1, hj2⟩⟩
  have henc_inj : Set.InjOn enc (brickTriTiling.window r : Set brickTriTiling.Cell) := by
    intro c1 _ c2 _ h
    cases c1 <;> cases c2 <;> simp only [enc, Prod.mk.injEq] at h
    · congr 1 <;> omega
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · congr 1 <;> omega
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · exact absurd h.1.1 (by decide)
    · congr 1 <;> omega
  have hle := Finset.card_le_card_of_injOn enc henc_mem henc_inj
  have hI0 : I0.card = r / 2 + 2 := by rw [Int.card_Icc]; dsimp only [q]; omega
  have hJ0 : J0.card = 2 * (r / 2) + 4 := by rw [Int.card_Icc]; dsimp only [q]; omega
  calc (brickTriTiling.window r).card
      ≤ T.card := hle
    _ = 3 * (r / 2 + 2) * (2 * (r / 2) + 4) := by
        simp [T, Finset.card_product, hI0, hJ0]

private lemma brickTriTiling_hasMean : HasMean brickTriTiling .cell 10000 (ENNReal.ofReal L_U) := by
  unfold HasMean
  apply tendsto_ofReal_of_tendsto
  simp_rw [meanOverColors_cell_eq]
  have hLB0 : 0 ≤ L_Brick := by
    have h1 : 0 ≤ aBrick 1 := by
      unfold aBrick colorExp
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold reachLT; split_ifs <;> norm_num) (by positivity)
    exact h1.trans (le_ciSup ⟨2, by rintro _ ⟨k, rfl⟩; exact aBrick_le_two k⟩ 1)
  have hLB2 : L_Brick ≤ 2 := ciSup_le aBrick_le_two
  have hLT0 : 0 ≤ L_Tri := by
    have h1 : 0 ≤ aTri 1 := by
      unfold aTri colorExp
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold reachLT; split_ifs <;> norm_num) (by positivity)
    exact h1.trans (le_ciSup ⟨2, by rintro _ ⟨k, rfl⟩; exact aTri_le_two k⟩ 1)
  have hLT2 : L_Tri ≤ 2 := ciSup_le aTri_le_two
  have hLU0 : 0 ≤ L_U := by unfold L_U; linarith
  have hLU2 : L_U ≤ 2 := by unfold L_U; linarith
  let ε : ℕ → ℝ := fun R =>
    |aBrick R - L_Brick| + |aTri R - L_Tri| + ((6 : ℝ) / 10000) ^ R / (1 - (6 : ℝ) / 10000)
  let C : ℕ → ℝ := fun R => 500 * (R : ℝ) + 4000
  refine tendsto_of_approx ε C 1 ?_ (fun R _ => by dsimp [C]; positivity) ?_
  · have h1 : Tendsto (fun R => |aBrick R - L_Brick|) atTop (𝓝 0) := by
      simpa [sub_self] using (aBrick_tendsto.sub (tendsto_const_nhds (x := L_Brick))).abs
    have h2 : Tendsto (fun R => |aTri R - L_Tri|) atTop (𝓝 0) := by
      simpa [sub_self] using (aTri_tendsto.sub (tendsto_const_nhds (x := L_Tri))).abs
    have h3 : Tendsto (fun R => ((6 : ℝ) / 10000) ^ R / (1 - (6 : ℝ) / 10000)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 6 / 10000) (by norm_num)).div_const (1 - (6 : ℝ) / 10000)
    simpa [ε] using (h1.add h2).add h3
  · intro R hR r hr
    have h0_mem : UCell.triL 0 0 (le_refl _) ∈ brickTriTiling.window r :=
      uTile_mem_window_of_pt (x := ((0 : ℝ), (0 : ℝ)))
        (by simp only [uTile, Set.mem_setOf_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
        (by
          simp only [windowBox, Set.mem_Icc, Prod.le_def]
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
          exact ⟨⟨by linarith, by linarith⟩, ⟨hr0, hr0⟩⟩)
    by_cases hbig : 8 * R + 40 ≤ r
    · let q : ℕ := r / 2
      have hq_big : 4 * R + 20 ≤ q := by dsimp [q]; omega
      let S : Finset ↥(brickTriTiling.window r) := Finset.univ
      let I1 : Finset ℤ := Finset.Icc (-(q : ℤ) + R + 4) (-(R : ℤ) - 4)
      let I2 : Finset ℤ := Finset.Icc ((R : ℤ) + 4) ((q : ℤ) - R - 4)
      let J0 : Finset ℤ := Finset.Icc (-(q : ℤ) + R + 4) ((q : ℤ) - R - 4)
      let g1 : ℤ × ℤ → ↥(brickTriTiling.window r) := fun p =>
        if h : p.1 < 0 ∧ -(r : ℤ) ≤ 2 * p.1 ∧ 2 * p.1 ≤ -2 ∧ -(r : ℤ) ≤ 2 * p.2 ∧ 2 * p.2 + 2 ≤ r then
          ⟨.brick p.1 p.2 h.1, brick_mem_window r p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
        else ⟨.triL 0 0 (le_refl _), h0_mem⟩
      let g2 : (ℤ × ℤ) × Bool → ↥(brickTriTiling.window r) := fun p =>
        if h : 0 ≤ p.1.1 ∧ 2 * p.1.1 + 2 ≤ r ∧ -(r : ℤ) ≤ 2 * p.1.2 ∧ 2 * p.1.2 + 2 ≤ r then
          ⟨if p.2 then .triU p.1.1 p.1.2 h.1 else .triL p.1.1 p.1.2 h.1,
            tri_mem_window r p.1.1 p.1.2 h.1 p.2 h.2.1 h.2.2.1 h.2.2.2⟩
        else ⟨.triL 0 0 (le_refl _), h0_mem⟩
      let G1 : Finset ↥(brickTriTiling.window r) := (I1 ×ˢ J0).image g1
      let G2 : Finset ↥(brickTriTiling.window r) := ((I2 ×ˢ J0) ×ˢ Finset.univ).image g2
      have hg1_ok : ∀ p ∈ I1 ×ˢ J0, p.1 < 0 ∧ -(r : ℤ) ≤ 2 * p.1 ∧ 2 * p.1 ≤ -2 ∧ -(r : ℤ) ≤ 2 * p.2 ∧ 2 * p.2 + 2 ≤ r := by
        intro p hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h1; obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp h2
        dsimp [q] at *; omega
      have hg2_ok : ∀ p ∈ (I2 ×ˢ J0) ×ˢ (Finset.univ : Finset Bool),
          0 ≤ p.1.1 ∧ 2 * p.1.1 + 2 ≤ r ∧ -(r : ℤ) ≤ 2 * p.1.2 ∧ 2 * p.1.2 + 2 ≤ r := by
        intro p hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_product.mp hp).1
        obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h1; obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp h2
        dsimp [q] at *; omega
      have hg1_inj : Set.InjOn g1 (I1 ×ˢ J0 : Finset (ℤ × ℤ)) := by
        intro p1 hp1 p2 hp2 heq
        have ok1 := hg1_ok p1 hp1; have ok2 := hg1_ok p2 hp2
        have hv := congrArg Subtype.val heq
        simp only [g1, ok1, ok2, ↓reduceDIte] at hv
        have hinj := UCell.brick.inj hv
        exact Prod.ext hinj.1 hinj.2
      have hg2_inj : Set.InjOn g2 (((I2 ×ˢ J0) ×ˢ (Finset.univ : Finset Bool)) : Finset ((ℤ × ℤ) × Bool)) := by
        intro p1 hp1 p2 hp2 heq
        have ok1 := hg2_ok p1 hp1; have ok2 := hg2_ok p2 hp2
        have hv := congrArg Subtype.val heq
        simp only [g2, ok1, ok2, ↓reduceDIte] at hv
        cases hb1 : p1.2 <;> cases hb2 : p2.2 <;> simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hv
        · have hinj := UCell.triL.inj hv
          exact Prod.ext (Prod.ext hinj.1 hinj.2) (by rw [hb1, hb2])
        · cases hv
        · cases hv
        · have hinj := UCell.triU.inj hv
          exact Prod.ext (Prod.ext hinj.1 hinj.2) (by rw [hb1, hb2])
      have hdisj : Disjoint G1 G2 := Finset.disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp h2
        have ok1 := hg1_ok p1 hp1; have ok2 := hg2_ok p2 hp2
        have hv := congrArg Subtype.val heq
        simp only [g1, g2, ok1, ok2, ↓reduceDIte] at hv
        cases hb : p2.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv <;> cases hv
      have hcardG1 : G1.card = (q - 2 * R - 7) * (2 * (q - R - 4) + 1) := by
        rw [Finset.card_image_of_injOn hg1_inj, Finset.card_product, Int.card_Icc, Int.card_Icc]
        have h1 : (-(R : ℤ) - 4 + 1 - (-(q : ℤ) + R + 4)).toNat = q - 2 * R - 7 := by omega
        have h2 : ((q : ℤ) - R - 4 + 1 - (-(q : ℤ) + R + 4)).toNat = 2 * (q - R - 4) + 1 := by omega
        rw [h1, h2]
      have hcardG2 : G2.card = 2 * G1.card := by
        rw [Finset.card_image_of_injOn hg2_inj, Finset.card_product, Finset.card_product,
          Finset.card_univ, Fintype.card_bool, Int.card_Icc, Int.card_Icc, hcardG1]
        have h1 : ((q : ℤ) - R - 4 + 1 - ((R : ℤ) + 4)).toNat = q - 2 * R - 7 := by omega
        have h2 : ((q : ℤ) - R - 4 + 1 - (-(q : ℤ) + R + 4)).toNat = 2 * (q - R - 4) + 1 := by omega
        rw [h1, h2]; ring
      have havg := avg_diff_bound_two S G1 G2 (Finset.subset_univ G1) (Finset.subset_univ G2) hdisj hcardG2
        ⟨⟨.triL 0 0 (le_refl _), h0_mem⟩, Finset.mem_univ _⟩
        (fun v => colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v : ℝ)))
        L_Brick L_Tri 2
        (fun v _ => by unfold colorExp; exact div_nonneg (Finset.sum_nonneg fun _ _ => by unfold cellsInCluster; positivity) (by positivity))
        (fun v _ => (colorExp_cells_le (brickTriTiling.patch r) 6 (uTile_deg_le r) (by norm_num : 6 < 10000) v).trans (by norm_num))
        hLB0 hLB2 hLT0 hLT2 (ε R) (by dsimp [ε]; positivity)
        (fun v hv => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          have ok := hg1_ok p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h1; obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp h2
          simp only [g1, ok, ↓reduceDIte]
          let v1 : ↥(brickTriTiling.window r) :=
            ⟨.brick p.1 p.2 ok.1, brick_mem_window r p.1 p.2 ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2⟩
          have htr := brickTriTiling_bulk_brick_trunc_eq r R hR p.1 p.2 ok.1
            (by dsimp [q] at *; omega) (by omega) (by dsimp [q] at *; omega) (by dsimp [q] at *; omega) v1.2
          have htb := colorExp_trunc_bounds (brickTriTiling.patch r) 6 (uTile_deg_le r) (by norm_num : 6 < 10000) v1 R
          rw [htr] at htb
          have htri_abs := abs_sub_le (colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v1 : ℝ))) (aBrick R) L_Brick
          rw [abs_of_nonneg htb.1] at htri_abs
          dsimp [ε]; linarith only [htri_abs, htb.2, abs_nonneg (aTri R - L_Tri)])
        (fun v hv => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          have ok := hg2_ok p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_product.mp hp).1
          obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h1; obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp h2
          simp only [g2, ok, ↓reduceDIte]
          let v2 : ↥(brickTriTiling.window r) :=
            ⟨if p.2 then .triU p.1.1 p.1.2 ok.1 else .triL p.1.1 p.1.2 ok.1,
              tri_mem_window r p.1.1 p.1.2 ok.1 p.2 ok.2.1 ok.2.2.1 ok.2.2.2⟩
          have htr := brickTriTiling_bulk_tri_trunc_eq r R hR p.1.1 p.1.2 ok.1 p.2
            (by omega) (by dsimp [q] at *; omega) (by dsimp [q] at *; omega) (by dsimp [q] at *; omega) v2.2
          have htb := colorExp_trunc_bounds (brickTriTiling.patch r) 6 (uTile_deg_le r) (by norm_num : 6 < 10000) v2 R
          rw [htr] at htb
          have htri_abs := abs_sub_le (colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v2 : ℝ))) (aTri R) L_Tri
          rw [abs_of_nonneg htb.1] at htri_abs
          dsimp [ε]; linarith only [htri_abs, htb.2, abs_nonneg (aBrick R - L_Brick)])
      have hSc_eq : (S.card : ℝ) = (Fintype.card ↥(brickTriTiling.window r) : ℝ) := by simp [S]
      have hS_le : S.card ≤ 3 * (q + 2) * (2 * q + 4) := by
        simpa [S, q] using brickTriTiling_window_card_le r
      have hG12_le_S : 3 * G1.card ≤ S.card := by
        have := Finset.card_le_card (Finset.subset_univ (G1 ∪ G2))
        rw [Finset.card_union_of_disjoint hdisj, hcardG2] at this
        dsimp only [S]; omega
      have hB_card : (S \ (G1 ∪ G2)).card = S.card - 3 * G1.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj, hcardG2]
        dsimp only [S]; omega
      have hB_le : (S \ (G1 ∪ G2)).card ≤ 3 * (6 * R + 36) * (2 * q + 4) := by
        rw [hB_card]
        have h1 : S.card - 3 * G1.card ≤ 3 * (q + 2) * (2 * q + 4) - 3 * G1.card := by omega
        refine h1.trans ?_
        rw [hcardG1]
        have hle1 : (q - 2 * R - 7) * (2 * (q - R - 4) + 1) ≤ (q + 2) * (2 * q + 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        zify [show 3 * ((q - 2 * R - 7) * (2 * (q - R - 4) + 1)) ≤ 3 * (q + 2) * (2 * q + 4) by nlinarith only [hle1]]
        have hz1 : ((q - 2 * R - 7 : ℕ) : ℤ) = (q : ℤ) - 2 * R - 7 := by omega
        have hz2 : ((q - R - 4 : ℕ) : ℤ) = (q : ℤ) - R - 4 := by omega
        rw [hz1, hz2]
        nlinarith only [show (4 * (R : ℤ) + 20) ≤ q from by exact_mod_cast hq_big, show (1 : ℤ) ≤ R from by exact_mod_cast hR]
      have hS_ge : 3 * (q / 2) * q ≤ S.card := by
        refine le_trans ?_ hG12_le_S
        rw [hcardG1]
        have h1 : q / 2 ≤ q - 2 * R - 7 := by omega
        have h2 : q ≤ 2 * (q - R - 4) + 1 := by omega
        nlinarith only [h1, h2]
      have hfrac : 2 * 2 * ((S \ (G1 ∪ G2)).card : ℝ) / S.card ≤ C R / r := by
        have hrp : (0 : ℝ) < r := by exact_mod_cast hr
        have hSp : (0 : ℝ) < S.card := by
          exact_mod_cast Finset.card_pos.mpr ⟨(⟨.triL 0 0 (le_refl _), h0_mem⟩ : ↥(brickTriTiling.window r)), Finset.mem_univ _⟩
        have hqr : (r : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast (by dsimp [q]; omega : r ≤ 2 * q + 1)
        have hB_r : ((S \ (G1 ∪ G2)).card : ℝ) ≤ 3 * (6 * (R : ℝ) + 36) * (2 * (q : ℝ) + 4) := by exact_mod_cast hB_le
        have hS_r : 3 * ((q : ℝ) / 2 - 1) * (q : ℝ) ≤ (S.card : ℝ) := by
          have : ((q / 2 : ℕ) : ℝ) ≥ (q : ℝ) / 2 - 1 := by
            have : q ≤ 2 * (q / 2) + 1 := by omega
            have : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hSr0 : 3 * ((q / 2 : ℕ) : ℝ) * (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge
          nlinarith only [this, hSr0, show (0 : ℝ) ≤ q by positivity]
        have hq20 : (20 : ℝ) ≤ q := by exact_mod_cast (by omega : 20 ≤ q)
        have hq2_S : (q : ℝ) ^ 2 ≤ (S.card : ℝ) := by nlinarith only [hS_r, hq20]
        have hq2_top : (2 * (q : ℝ) + 4) * (r : ℝ) ≤ 5 * (q : ℝ) ^ 2 := by
          nlinarith only [hqr, hq20]
        have hB_r' : 2 * 2 * ((S \ (G1 ∪ G2)).card : ℝ) * (r : ℝ) ≤
            (360 * (R : ℝ) + 2160) * (q : ℝ) ^ 2 := by
          have h1 : 2 * 2 * ((S \ (G1 ∪ G2)).card : ℝ) * (r : ℝ) ≤
              12 * (6 * (R : ℝ) + 36) * ((2 * (q : ℝ) + 4) * (r : ℝ)) := by
            have : 0 ≤ (r : ℝ) := hrp.le
            nlinarith only [hB_r, this]
          have h2 : 0 ≤ 12 * (6 * (R : ℝ) + 36) := by positivity
          nlinarith only [h1, h2, hq2_top]
        rw [div_le_div_iff₀ hSp hrp]
        dsimp [C]
        have hCR : (360 * (R : ℝ) + 2160) ≤ 500 * (R : ℝ) + 4000 := by
          linarith [show (0 : ℝ) ≤ R by positivity]
        nlinarith only [hB_r', hq2_S, hCR, show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity]
      rw [hSc_eq] at havg hfrac
      have hgoal : |(∑ v : ↥(brickTriTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v : ℝ))) /
          (Fintype.card ↥(brickTriTiling.window r) : ℝ) - L_U| ≤
          ε R + 2 * 2 * ((S \ (G1 ∪ G2)).card : ℝ) / (Fintype.card ↥(brickTriTiling.window r) : ℝ) := by
        simpa only [L_U, S] using havg
      linarith only [hgoal, hfrac]
    · have hSc : (0 : ℝ) < Fintype.card ↥(brickTriTiling.window r) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨.triL 0 0 (le_refl _), h0_mem⟩ : ↥(brickTriTiling.window r))⟩
      have h0 : 0 ≤ (∑ v : ↥(brickTriTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v : ℝ))) / Fintype.card ↥(brickTriTiling.window r) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => by unfold colorExp; exact div_nonneg (Finset.sum_nonneg fun _ _ => by unfold cellsInCluster; positivity) (by positivity)) hSc.le
      have h2 : (∑ v : ↥(brickTriTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v : ℝ))) / Fintype.card ↥(brickTriTiling.window r) ≤ 2 := by
        rw [div_le_iff₀ hSc]
        calc ∑ v : ↥(brickTriTiling.window r), _ ≤ ∑ _v : ↥(brickTriTiling.window r), (2 : ℝ) :=
              Finset.sum_le_sum fun v _ => (colorExp_cells_le (brickTriTiling.patch r) 6 (uTile_deg_le r) (by norm_num : 6 < 10000) v).trans (by norm_num)
          _ = 2 * Fintype.card ↥(brickTriTiling.window r) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hbig_le : (r : ℝ) ≤ 8 * (R : ℝ) + 40 := by exact_mod_cast (by omega : r ≤ 8 * R + 40)
      have hrp : (0 : ℝ) < r := by exact_mod_cast hr
      have hcr : 2 ≤ C R / r := by rw [le_div_iff₀ hrp]; dsimp [C]; linarith
      have habs : |(∑ v : ↥(brickTriTiling.window r), colorExp 10000 (fun c => (cellsInCluster (monoGraph (brickTriTiling.patch r) c) v : ℝ))) / Fintype.card ↥(brickTriTiling.window r) - L_U| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      have hε0 : 0 ≤ ε R := by dsimp [ε]; positivity
      linarith

/-! ### Part 3: `L_U_upper_bound` and `OMA.solution` -/

private lemma L_U_upper_bound :
    L_U ≤ (1 : ℝ) + 4 / 10000 + 10 / (10000 : ℝ) ^ 2 +
      ((6 : ℝ) / 10000) ^ 3 / (1 - (6 : ℝ) / 10000) := by
  have hB : L_Brick ≤ (1 : ℝ) + 6 / 10000 + 18 / (10000 : ℝ) ^ 2 +
      ((6 : ℝ) / 10000) ^ 3 / (1 - (6 : ℝ) / 10000) := by
    refine ciSup_le fun R => ?_
    let v0 : ↥(brickTriTiling.window (4 * R + 20)) :=
      ⟨.brick (-(R : ℤ) - 4) 0 (by omega),
        brick_mem_window (4 * R + 20) (-(R : ℤ) - 4) 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have htr := (colorExp_trunc_bounds (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
      (by norm_num : 6 < 10000) v0 R).1
    have hbp := brickTriTiling_bulk_brick_params (4 * R + 20) (-(R : ℤ) - 4) 0 (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hbp1 : ((brickTriTiling.patch (4 * R + 20)).neighborFinset v0).card = 6 := hbp.1
    have hbp2 : p2Count (brickTriTiling.patch (4 * R + 20)) v0 = 18 := hbp.2
    have hexp := (colorExp_cells_expansion (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
      (by norm_num : 6 < 10000) v0).2
    rw [hbp1, hbp2] at hexp
    unfold aBrick; linarith only [htr, hexp]
  have hT : L_Tri ≤ (1 : ℝ) + 3 / 10000 + 6 / (10000 : ℝ) ^ 2 +
      ((6 : ℝ) / 10000) ^ 3 / (1 - (6 : ℝ) / 10000) := by
    refine ciSup_le fun R => ?_
    let v0 : ↥(brickTriTiling.window (4 * R + 20)) :=
      ⟨.triL ((R : ℤ) + 4) 0 (by omega),
        tri_mem_window (4 * R + 20) ((R : ℤ) + 4) 0 (by omega) false (by omega) (by omega) (by omega)⟩
    have htr := (colorExp_trunc_bounds (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
      (by norm_num : 6 < 10000) v0 R).1
    have hbp := brickTriTiling_bulk_tri_params (4 * R + 20) ((R : ℤ) + 4) 0 (by omega) false
      (by omega) (by omega) (by omega) (by omega)
    have hbp1 : ((brickTriTiling.patch (4 * R + 20)).neighborFinset v0).card = 3 := hbp.1
    have hbp2 : p2Count (brickTriTiling.patch (4 * R + 20)) v0 = 6 := hbp.2
    have hexp := (colorExp_cells_expansion (brickTriTiling.patch (4 * R + 20)) 6 (uTile_deg_le (4 * R + 20))
      (by norm_num : 6 < 10000) v0).2
    rw [hbp1, hbp2] at hexp
    unfold aTri; linarith only [htr, hexp]
  unfold L_U; linarith only [hB, hT]

end MO407222_H4

theorem OMA.solution : OMA.R_mo_407222_R1_H4_R1.H4 := by
  intro hdet
  have hlt : MO407222_H4.L_U < MO407222_H4.L_T := by
    have h1 := MO407222_H4.L_T_lower_bound
    have h2 := MO407222_H4.L_U_upper_bound
    norm_num at h1 h2 ⊢; linarith
  have hLT_pos : 0 < MO407222_H4.L_T := by
    have h1 := MO407222_H4.L_T_lower_bound; norm_num at h1; linarith
  have heq := hdet 10000 (by norm_num) MO407222_H4.sqTiling MO407222_H4.brickTriTiling 4
    (ENNReal.ofReal MO407222_H4.L_T) (ENNReal.ofReal MO407222_H4.L_U)
    MO407222_H4.sqTiling_hasCornerMean MO407222_H4.brickTriTiling_hasCornerMean
    MO407222_H4.sqTiling_hasMean MO407222_H4.brickTriTiling_hasMean
  have hne : ENNReal.ofReal MO407222_H4.L_U < ENNReal.ofReal MO407222_H4.L_T :=
    (ENNReal.ofReal_lt_ofReal_iff hLT_pos).mpr hlt
  exact hne.ne heq.symm

