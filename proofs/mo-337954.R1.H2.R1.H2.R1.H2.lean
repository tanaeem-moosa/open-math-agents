import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_mo_337954_R1_H2_R1_H2_R1

private lemma odd_b_of_eq {d m b : ℕ} (hd6 : d % 6 = 1)
    (heq : 243 * d * b ^ 2 + d ^ 3 + 12 = 32 * m ^ 3) : b % 2 = 1 := by
  have hd2 : d % 2 = 1 := by omega
  have hb2 : b ^ 2 % 2 = 1 := by
    have hmod := congrArg (· % 2) heq
    have hpow : d ^ 3 % 2 = 1 := by
      simp [pow_succ, Nat.mul_mod, hd2]
    have hmul : 243 * d * b ^ 2 % 2 = b ^ 2 % 2 := by
      simp [Nat.mul_mod, hd2]
    omega
  by_contra hne
  have hb0 : b % 2 = 0 := by omega
  have : b ^ 2 % 2 = 0 := by simp [sq, Nat.mul_mod, hb0]
  omega

end OMA.R_mo_337954_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1.H2 := by
  intro d m b hd6 _hdm heq
  have hd2 : d % 2 = 1 := by omega
  have hb2 : b % 2 = 1 := OMA.R_mo_337954_R1_H2_R1_H2_R1.odd_b_of_eq hd6 heq
  refine ⟨((d : ℤ) - (b : ℤ)) / 2, by omega, ?_⟩
  set a : ℤ := ((d : ℤ) - (b : ℤ)) / 2
  have htr : 2 * a + (b : ℤ) = (d : ℤ) := by omega
  have heqZ :
      243 * (d : ℤ) * (b : ℤ) ^ 2 + (d : ℤ) ^ 3 + 12 = 32 * (m : ℤ) ^ 3 := by
    exact_mod_cast heq
  have h4 :
      4 * ((d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2)) =
        4 * (8 * (m : ℤ) ^ 3 - 3) := by
    calc
      4 * ((d : ℤ) * (a ^ 2 + a * (b : ℤ) + 61 * (b : ℤ) ^ 2))
          = (d : ℤ) * ((2 * a + (b : ℤ)) ^ 2 + 243 * (b : ℤ) ^ 2) := by ring
      _ = (d : ℤ) * ((d : ℤ) ^ 2 + 243 * (b : ℤ) ^ 2) := by rw [htr]
      _ = 243 * (d : ℤ) * (b : ℤ) ^ 2 + (d : ℤ) ^ 3 := by ring
      _ = 32 * (m : ℤ) ^ 3 - 12 := by linarith
      _ = 4 * (8 * (m : ℤ) ^ 3 - 3) := by ring
  linarith
