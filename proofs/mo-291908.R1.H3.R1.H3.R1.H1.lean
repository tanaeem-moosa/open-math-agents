import OMAReductions.R_mo_291908_R1_H3_R1_H3_R1
import Mathlib

-- Step mo-291908.R1.H3.R1.H3.R1.H1: growth of U(w, k) and M₀ ≤ n lower bound
-- Credit: @tanaeem-moosa

theorem OMA.solution : OMA.R_mo_291908_R1_H3_R1_H3_R1.H1 := by
  intro w M₀ S₀ hw
  set Q : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2
  have hQ_pos : 0 < Q := by
    apply Finset.prod_pos
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    exact pow_pos hpr.pos 2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max w M₀ + 1)
  refine ⟨max (Q * S₀ + 1) q, fun k hk => ?_⟩
  have hk1 : Q * S₀ + 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : q ≤ k := le_trans (le_max_right _ _) hk
  set U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
  constructor
  · have himg_sub : (Finset.range S₀).image (fun j => Q * j + 1) ⊆ U := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      have hj_lt : j < S₀ := Finset.mem_range.mp hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩, ?_⟩
      · have hle : Q * j + 1 ≤ Q * S₀ + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left Q (le_of_lt hj_lt)) 1
        exact le_trans hle hk1
      · intro p hpw hpp hdvd
        have hp_mem : p ∈ (Finset.range (w + 1)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpw), hpp⟩
        have hpQ : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun r => r ^ 2) hp_mem
        have hpQj : p ^ 2 ∣ Q * j := dvd_mul_of_dvd_left hpQ j
        have hp1 : p ^ 2 ∣ 1 := (Nat.dvd_add_right hpQj).mp hdvd
        have hge2 : 2 ≤ p := hpp.two_le
        have hle1 : p ^ 2 ≤ 1 := Nat.le_of_dvd (by norm_num) hp1
        nlinarith
    have hinj : Function.Injective (fun j => Q * j + 1) := by
      intro a b hab
      have hmul : Q * a = Q * b := Nat.add_right_cancel hab
      exact Nat.eq_of_mul_eq_mul_left hQ_pos hmul
    calc S₀ = (Finset.range S₀).card := (Finset.card_range S₀).symm
      _ = ((Finset.range S₀).image (fun j => Q * j + 1)).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ U.card := Finset.card_le_card himg_sub
  · intro n hQ_dvd hnsqf
    by_contra hlt
    have hlt' : n < M₀ := Nat.lt_of_not_ge hlt
    have hn_lt_q : n < q := by
      have : M₀ < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right w M₀)) hq_ge
      omega
    set m : ℕ := q - n
    have hm_in_U : m ∈ U := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro p hpw hpp hdvd_m
      have hp_mem : p ∈ (Finset.range (w + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpw), hpp⟩
      have hpQ : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun r => r ^ 2) hp_mem
      have hdvd_n : p ^ 2 ∣ n := dvd_trans hpQ hQ_dvd
      have hdvd_q : p ^ 2 ∣ q := by
        have hadd : n + m = q := Nat.add_sub_of_le (le_of_lt hn_lt_q)
        rw [← hadd]
        exact dvd_add hdvd_n hdvd_m
      have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by norm_num)) hdvd_q
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_prime).mp hp_dvd_q
      have hw_lt_q : w < q := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left w M₀)) hq_ge
      omega
    have hnot_sqf : ¬ Squarefree (n + m) := hnsqf m hm_in_U
    have hadd : n + m = q := Nat.add_sub_of_le (le_of_lt hn_lt_q)
    rw [hadd] at hnot_sqf
    exact hnot_sqf hq_prime.squarefree
