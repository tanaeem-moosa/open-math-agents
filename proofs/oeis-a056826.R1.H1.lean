import OMAReductions.R_oeis_a056826_R1
import Mathlib

namespace OMA.P_oeis_a056826_R1_H1

private def MASK100 : ℕ := 159085582874019712269820766380

private def PRIM100 : ℕ := 2305567963945518424753102147331756070

private def isP (p : ℕ) : Bool :=
  if p ≤ 100 then MASK100 / 2 ^ p % 2 == 1
  else decide (p < 10201) && Nat.gcd p PRIM100 == 1

private theorem small_char : ∀ p, p < 101 →
    (MASK100 / 2 ^ p % 2 = 1 ↔ (2 ≤ p ∧ ∀ m, m < p → 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

private theorem prim_dvd : ∀ r, r < 101 → MASK100 / 2 ^ r % 2 = 1 → PRIM100 % r = 0 := by
  decide +kernel

private theorem small_prime_iff (p : ℕ) (hp : p ≤ 100) : MASK100 / 2 ^ p % 2 = 1 ↔ p.Prime := by
  rw [small_char p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

private theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  split_ifs at h with hp
  · exact (small_prime_iff p hp).1 (by simpa using h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hlt, hg⟩ := h
    by_contra hnp
    have hpos : 0 < p := by omega
    have hsq := Nat.minFac_sq_le_self hpos hnp
    have hr : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hr100 : Nat.minFac p ≤ 100 := by
      by_contra hc
      have h101 := Nat.pow_le_pow_left (show 101 ≤ Nat.minFac p by omega) 2
      omega
    have hrP : Nat.minFac p ∣ PRIM100 :=
      Nat.dvd_of_mod_eq_zero (prim_dvd _ (by omega) ((small_prime_iff _ hr100).2 hr))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
    rw [hg] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.1 hd)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private def facProd (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

private lemma dvd_facProd_imp_mem (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ facProd L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [facProd] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have heq : hd.1 = r := ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

private lemma prime_of_pocklington (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N)
    (hL : ∀ qe ∈ L, qe.1.Prime)
    (hFdvd : facProd L ∣ N - 1)
    (hF2 : N < facProd L * facProd L)
    (ha1 : powMod a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < powMod a ((N - 1) / qe.1) N ∧
      Nat.gcd (powMod a ((N - 1) / qe.1) N - 1) N = 1) :
    N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < facProd L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← powMod_eq a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : facProd L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ facProd L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := dvd_facProd_imp_mem L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]
          rfl
        rw [hfac_div]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq
          rw [hq.factorization_self]
          omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
          omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := powMod a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_eq a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem
        rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        have h1 : r % p = a ^ ((N - 1) / q) % p := by
          rw [hr_eq]
          exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [x] using hxdiv
        have h3 : a ^ ((N - 1) / q) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        exact h1.trans h3
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private def checkPockNode (known : List ℕ) (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := facProd L
  decide (1 < p) &&
    L.all (fun qe => known.elem qe.1) &&
    ((p - 1) % F == 0) &&
    decide (p < F * F) &&
    (powMod a (p - 1) p == 1) &&
    L.all (fun qe =>
      let r := powMod a ((p - 1) / qe.1) p
      decide (1 < r) && (Nat.gcd (r - 1) p == 1))

private lemma checkPockNode_sound {known : List ℕ} (hk : ∀ x ∈ known, x.Prime)
    {p a : ℕ} {L : List (ℕ × ℕ)} (hc : checkPockNode known p a L = true) : p.Prime := by
  simp only [checkPockNode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.elem_eq_mem, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hp1, hL⟩, hdvd⟩, hF2⟩, ha1⟩, hag⟩ := hc
  exact prime_of_pocklington p a L hp1 (fun qe hq => hk _ (hL qe hq))
    (Nat.dvd_of_mod_eq_zero hdvd) hF2 ha1 (fun qe hq => hag qe hq)

private def checkChain (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, a, L) :: rest => checkPockNode known p a L && checkChain (p :: known) rest

private lemma checkChain_sound (known : List ℕ) (hk : ∀ x ∈ known, x.Prime)
    (nodes : List (ℕ × ℕ × List (ℕ × ℕ))) (hc : checkChain known nodes = true)
    {t : ℕ} (ht : t ∈ nodes.map Prod.fst) : t.Prime := by
  induction nodes generalizing known with
  | nil => simp at ht
  | cons nd rest ih =>
    rcases nd with ⟨p, a, L⟩
    simp only [checkChain, Bool.and_eq_true, List.map_cons] at hc ht
    have hp : p.Prime := checkPockNode_sound hk hc.1
    rcases List.mem_cons.mp ht with rfl | hrest
    · exact hp
    · refine ih (p :: known) (fun x hx => ?_) hc.2 hrest
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hp
      · exact hk x hmem

private def basePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 53, 59, 71, 107, 139, 157, 179, 199, 263, 293, 313, 397, 521, 733, 839, 1097, 1439, 1483, 1873, 2011, 3499, 3907, 4133, 4363, 6007, 7207, 8269, 9817, 9829]

private theorem basePrimes_ok : basePrimes.all isP = true := by
  decide +kernel

private def pockChain : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (15913, 5, [(2, 3), (3, 2), (13, 1), (17, 1)]),
  (58787, 2, [(2, 1), (7, 1), (13, 1), (17, 1), (19, 1)]),
  (245753, 3, [(2, 3), (13, 1), (17, 1), (139, 1)]),
  (251057, 3, [(2, 4), (13, 1), (17, 1), (71, 1)]),
  (127529, 3, [(2, 3), (19, 1), (839, 1)]),
  (1530349, 6, [(2, 2), (3, 1), (127529, 1)]),
  (18557449, 23, [(2, 3), (3, 1), (7, 1), (13, 1), (29, 1), (293, 1)]),
  (1402653058171, 12, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (199, 1), (263, 1), (9817, 1)]),
  (17146111, 3, [(2, 1), (3, 1), (5, 1), (521, 1), (1097, 1)]),
  (1924513790863, 3, [(2, 1), (3, 1), (13, 1), (1439, 1), (17146111, 1)]),
  (281420912955937, 5, [(2, 5), (3, 1), (13, 1), (59, 1), (2011, 1)]),
  (46567, 3, [(2, 1), (3, 2), (13, 1), (199, 1)]),
  (13331, 2, [(2, 1), (5, 1), (31, 1), (43, 1)]),
  (418007, 5, [(2, 1), (29, 1), (7207, 1)]),
  (2508043, 2, [(2, 1), (3, 1), (418007, 1)]),
  (66869442467, 2, [(2, 1), (13331, 1), (2508043, 1)]),
  (2024041062784512851, 6, [(2, 1), (5, 2), (13, 1), (46567, 1), (66869442467, 1)]),
  (11971, 10, [(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]),
  (808571116422079597, 5, [(2, 2), (3, 3), (29, 1), (107, 1), (11971, 1)]),
  (18515925534213339494282994637, 2, [(2, 2), (3, 2), (13, 1), (808571116422079597, 1)]),
  (23629, 2, [(2, 2), (3, 1), (11, 1), (179, 1)]),
  (12995951, 11, [(2, 1), (5, 2), (11, 1), (23629, 1)]),
  (45928080712531, 2, [(2, 1), (3, 4), (5, 1), (4363, 1), (12995951, 1)]),
  (1138924545509343739, 3, [(2, 1), (3, 1), (4133, 1), (45928080712531, 1)]),
  (26698669195830035929639, 3, [(2, 1), (3, 1), (3907, 1), (1138924545509343739, 1)]),
  (346925561398998693363198745164754923736919, 7, [(2, 1), (23, 1), (733, 1), (26698669195830035929639, 1)]),
  (5682640695715598597289195445798685650810733221, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (346925561398998693363198745164754923736919, 1)]),
  (3610674520568329405459071335304556918624821560331986013888631685758611388122113301633101835921047025427043478640629387386415503713486773922388609062634694203854853166695692495595837056285464730809495964484508839337484703281179717890621735258296719450661702077441654855948085900910899941664480583529973080757464941119429914486420618493798744201, 19, [(2, 3), (3, 2), (5, 2), (7, 1), (13, 2), (17, 1), (29, 1), (53, 1), (157, 1), (313, 1), (397, 1), (1483, 1), (1873, 1), (3499, 1), (6007, 1), (8269, 1), (9829, 1), (15913, 1), (58787, 1), (245753, 1), (251057, 1), (1530349, 1), (18557449, 1), (1402653058171, 1), (1924513790863, 1), (281420912955937, 1), (2024041062784512851, 1), (18515925534213339494282994637, 1), (5682640695715598597289195445798685650810733221, 1)])
]

set_option maxHeartbeats 4000000 in
private theorem pockChain_ok : checkChain basePrimes pockChain = true := by
  decide +kernel

private def targetN : ℕ := 3610674520568329405459071335304556918624821560331986013888631685758611388122113301633101835921047025427043478640629387386415503713486773922388609062634694203854853166695692495595837056285464730809495964484508839337484703281179717890621735258296719450661702077441654855948085900910899941664480583529973080757464941119429914486420618493798744201

private theorem targetN_eq : (157 ^ (157 : ℕ) + 1) / 158 = targetN := by
  decide +kernel

private theorem targetN_mem : targetN ∈ pockChain.map Prod.fst := by
  decide

end OMA.P_oeis_a056826_R1_H1

theorem OMA.solution : OMA.R_oeis_a056826_R1.H1 := by
  rw [OMA.R_oeis_a056826_R1.H1.eq_def]
  rw [OMA.P_oeis_a056826_R1_H1.targetN_eq]
  exact OMA.P_oeis_a056826_R1_H1.checkChain_sound
    OMA.P_oeis_a056826_R1_H1.basePrimes
    (fun x hx => OMA.P_oeis_a056826_R1_H1.isP_sound x
      (List.all_eq_true.mp OMA.P_oeis_a056826_R1_H1.basePrimes_ok x hx))
    OMA.P_oeis_a056826_R1_H1.pockChain
    OMA.P_oeis_a056826_R1_H1.pockChain_ok
    OMA.P_oeis_a056826_R1_H1.targetN_mem
