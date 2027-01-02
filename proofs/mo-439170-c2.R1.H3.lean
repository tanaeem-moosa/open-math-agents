import OMAReductions.R_mo_439170_c2_R1

-- Proof of mo-439170-c2.R1.H3: connectivity of small odd numbers to the empty set in the link of {p}.
-- Uses induction on m for P (1 + p * m) and Fermat's little theorem a^(p - 1) = 1 + p * M.
-- Credit: @tanaeem-moosa

namespace OMA.R_mo_439170_c2_R1_H3

open OMA.S_mo_439170_c2

private def L (p : OddPrime) (A B : Vertex) : Prop :=
  A.Finite ∧ B.Finite ∧ A ≠ {p} ∧ B ≠ {p} ∧ A ≠ B ∧ Realizes {p} A B

private lemma P_one : P 1 = ∅ := by
  ext q
  simp only [P, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have hd : q.val ∣ 1 := by exact_mod_cast h
  have := Nat.le_of_dvd one_pos hd
  have := q.property.2
  omega

private lemma P_prime (p : OddPrime) : P (p.val : ℤ) = {p} := by
  ext q
  simp only [P, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have hd : q.val ∣ p.val := by exact_mod_cast h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property.1 p.property.1).mp hd)
  · rintro rfl; exact dvd_refl _

private lemma P_finite_of_pos {n : ℕ} (hn : 0 < n) : (P (n : ℤ)).Finite := by
  have hsub : P (n : ℤ) ⊆ {q : OddPrime | q.val ≤ n} := by
    intro q hq
    have hd : q.val ∣ n := by exact_mod_cast (show (q.val : ℤ) ∣ n from hq)
    exact Nat.le_of_dvd hn hd
  have hfin : ({q : OddPrime | q.val ≤ n}).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    exact (Set.finite_Iic n).subset (by rintro _ ⟨q, hq, rfl⟩; exact hq)
  exact hfin.subset hsub

private lemma P_pow {a k : ℕ} (hk : k ≠ 0) : P ((a ^ k : ℕ) : ℤ) = P (a : ℤ) := by
  ext q
  simp only [P, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hd : q.val ∣ a ^ k := by exact_mod_cast h
    exact_mod_cast q.property.1.dvd_of_dvd_pow hd
  · intro h
    have hd : q.val ∣ a := by exact_mod_cast h
    exact_mod_cast dvd_pow hd hk

private lemma P_one_add_mul_ne_singleton (p : OddPrime) (k : ℕ) :
    P ((1 + p.val * k : ℕ) : ℤ) ≠ {p} := by
  intro heq
  have hp_mem : p ∈ P ((1 + p.val * k : ℕ) : ℤ) := by rw [heq]; exact Set.mem_singleton p
  have hd : p.val ∣ 1 + p.val * k := by exact_mod_cast (show (p.val : ℤ) ∣ ((1 + p.val * k : ℕ) : ℤ) from hp_mem)
  have hd1 : p.val ∣ 1 := by
    have := Nat.dvd_sub hd (dvd_mul_right p.val k)
    simpa [Nat.add_sub_cancel] using this
  have := Nat.le_of_dvd one_pos hd1
  have := p.property.2
  omega

private lemma reachable_one_add_mul (p : OddPrime) :
    ∀ m : ℕ, Relation.ReflTransGen (L p) ∅ (P ((1 + p.val * m : ℕ) : ℤ))
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.cast_one, P_one]
    exact Relation.ReflTransGen.refl
  | m + 1 => by
    have ih := reachable_one_add_mul p m
    set A : Vertex := P ((1 + p.val * m : ℕ) : ℤ)
    set B : Vertex := P ((1 + p.val * (m + 1) : ℕ) : ℤ)
    by_cases hAB : A = B
    · exact hAB ▸ ih
    · refine ih.tail ⟨P_finite_of_pos (by omega), P_finite_of_pos (by omega),
        P_one_add_mul_ne_singleton p m, P_one_add_mul_ne_singleton p (m + 1), hAB, ?_⟩
      refine ⟨(p.val : ℤ), ((1 + p.val * m : ℕ) : ℤ), P_prime p, rfl, ?_⟩
      congr 1
      push_cast
      ring

end OMA.R_mo_439170_c2_R1_H3

theorem OMA.solution : OMA.R_mo_439170_c2_R1.H3 := by
  intro p a ha1 hap _
  have : Fact p.val.Prime := ⟨p.property.1⟩
  have ha_nz : (a : ZMod p.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hflt : (a : ZMod p.val) ^ (p.val - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one ha_nz
  have hpow_ge : 1 ≤ a ^ (p.val - 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd : p.val ∣ a ^ (p.val - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_one, hflt, sub_self]
  obtain ⟨M, hM⟩ := hdvd
  have heq : 1 + p.val * M = a ^ (p.val - 1) := by omega
  have hreach := OMA.R_mo_439170_c2_R1_H3.reachable_one_add_mul p M
  rw [heq, OMA.R_mo_439170_c2_R1_H3.P_pow (by have := p.property.2; omega)] at hreach
  exact hreach
