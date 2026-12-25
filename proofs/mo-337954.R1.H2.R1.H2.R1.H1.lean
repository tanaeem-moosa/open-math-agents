import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
import Mathlib

namespace Mo337954H1

private lemma hensel_mod_243 :
    ∀ t : Fin 81,
      (32 * (6 * (3 * t.val + 1) ^ 2 + 74 * (3 * t.val + 1) + 3) ^ 3) % 243 =
        ((3 * t.val + 1) ^ 3 + 12) % 243 := by
  decide

private lemma cube_congr_243 {x y : ℕ} (h : x % 81 = y % 81) :
    x ^ 3 % 243 = y ^ 3 % 243 := by
  have hdvd : (81 : ℤ) ∣ (x : ℤ) - (y : ℤ) := by omega
  rcases hdvd with ⟨k, hk⟩
  have hdiff : (x : ℤ) ^ 3 - (y : ℤ) ^ 3 =
      243 * k * ((y : ℤ) ^ 2 + 81 * (y : ℤ) * k + 2187 * k ^ 2) := by
    have hx : (x : ℤ) = (y : ℤ) + 81 * k := by linarith
    rw [hx]
    ring
  have hq : (x : ℤ) ^ 3 =
      (y : ℤ) ^ 3 + 243 * (k * ((y : ℤ) ^ 2 + 81 * (y : ℤ) * k + 2187 * k ^ 2)) := by
    linarith
  have hmodZ : ((x ^ 3 : ℕ) : ℤ) % 243 = ((y ^ 3 : ℕ) : ℤ) % 243 := by
    have hq' : ((x ^ 3 : ℕ) : ℤ) =
        ((y ^ 3 : ℕ) : ℤ) + 243 * (k * ((y : ℤ) ^ 2 + 81 * (y : ℤ) * k + 2187 * k ^ 2)) := by
      push_cast
      exact hq
    omega
  exact_mod_cast hmodZ

private lemma dvd_243_sub {d m : ℕ} (hd6 : d % 6 = 1) (_hle : d ^ 3 + 12 ≤ 32 * m ^ 3)
    (hm81 : m % 81 = (6 * d ^ 2 + 74 * d + 3) % 81) :
    243 ∣ 32 * m ^ 3 - (d ^ 3 + 12) := by
  set d₀ : ℕ := 3 * ((d / 3) % 81) + 1
  have hd_eq : d % 243 = d₀ := by
    have : d % 3 = 1 := by omega
    omega
  have hd_mod81 : d % 81 = d₀ % 81 := by omega
  set m₀ : ℕ := 6 * d₀ ^ 2 + 74 * d₀ + 3
  have hm_mod81 : m % 81 = m₀ % 81 := by
    rw [hm81]
    have hZ : (6 * d ^ 2 + 74 * d + 3 : ℕ) % 81 = (6 * d₀ ^ 2 + 74 * d₀ + 3 : ℕ) % 81 := by
      have : d % 81 = d₀ % 81 := hd_mod81
      simp [sq, Nat.add_mod, Nat.mul_mod, this]
    exact hZ
  have hm3 : m ^ 3 % 243 = m₀ ^ 3 % 243 := cube_congr_243 hm_mod81
  have hd3 : d ^ 3 % 243 = d₀ ^ 3 % 243 := by
    have hdd : d % 243 = d₀ % 243 := by omega
    simp [pow_succ, Nat.mul_mod, hdd]
  have hbase : (32 * m₀ ^ 3) % 243 = (d₀ ^ 3 + 12) % 243 :=
    hensel_mod_243 ⟨(d / 3) % 81, Nat.mod_lt _ (by norm_num)⟩
  have hcong : (32 * m ^ 3) % 243 = (d ^ 3 + 12) % 243 := by
    calc
      (32 * m ^ 3) % 243 = (32 % 243 * (m ^ 3 % 243)) % 243 := Nat.mul_mod 32 (m ^ 3) 243
      _ = (32 % 243 * (m₀ ^ 3 % 243)) % 243 := by rw [hm3]
      _ = (32 * m₀ ^ 3) % 243 := (Nat.mul_mod 32 (m₀ ^ 3) 243).symm
      _ = (d₀ ^ 3 + 12) % 243 := hbase
      _ = (d₀ ^ 3 % 243 + 12 % 243) % 243 := Nat.add_mod (d₀ ^ 3) 12 243
      _ = (d ^ 3 % 243 + 12 % 243) % 243 := by rw [hd3]
      _ = (d ^ 3 + 12) % 243 := (Nat.add_mod (d ^ 3) 12 243).symm
  omega

end Mo337954H1

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1.H1 := by
  intro d m hd6 hdm hdiv hm81
  have hm_pos : 1 ≤ m := by omega
  have hle : d ^ 3 + 12 ≤ 32 * m ^ 3 := by
    have hd_cube : d ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left (le_of_lt hdm) 3
    have h8 : (2 * m) ^ 3 = 8 * m ^ 3 := by ring
    have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm_pos
    omega
  refine ⟨hle, ?_⟩
  have h243 : 243 ∣ 32 * m ^ 3 - (d ^ 3 + 12) := Mo337954H1.dvd_243_sub hd6 hle hm81
  have hd_dvd : d ∣ 32 * m ^ 3 - (d ^ 3 + 12) := by
    have h8m : 3 ≤ 8 * m ^ 3 := by
      have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm_pos
      omega
    have heq : 32 * m ^ 3 - (d ^ 3 + 12) = 4 * (8 * m ^ 3 - 3) - d ^ 3 := by omega
    rw [heq]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hdiv 4) (dvd_pow_self d (by norm_num))
  have hcop : Nat.Coprime 243 d := by
    have h3 : ¬ 3 ∣ d := by omega
    have hcop3 : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr h3
    simpa [show (243 : ℕ) = 3 ^ 5 by norm_num] using hcop3.pow_left 5
  exact hcop.mul_dvd_of_dvd_of_dvd h243 hd_dvd
