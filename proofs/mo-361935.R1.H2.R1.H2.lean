import OMAReductions.R_mo_361935_R1_H2_R1
import Mathlib

-- Step mo-361935.R1.H2.R1.H2: hypothesis H2 of reduction mo-361935.R1.H2.R1
-- Credit: @tanaeem-moosa

open OMA.S_mo_361935 Turing StateTransition

namespace Mo361935H2

private def isNotWordSep : Glyph → Bool
  | Glyph.wordSep => false
  | _ => true

private def isNotCoordSep : Glyph → Bool
  | Glyph.coordSep => false
  | _ => true

private def isOne : Glyph → Bool
  | Glyph.one => true
  | _ => false

private def natOfBits : List Glyph → ℕ :=
  List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0

private def intOfNat (m : ℕ) : ℤ :=
  if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)

private def capNatAux (L : ℕ) : ℕ → List Glyph → ℕ
  | acc, [] => acc
  | acc, g :: gs => capNatAux L (min (L + 1) (2 * acc + if isOne g then 1 else 0)) gs

private def capNat (L : ℕ) (bits : List Glyph) : ℕ :=
  capNatAux L 0 bits

private def evenUp (m : ℕ) : ℕ :=
  if m % 2 = 0 then m else m + 1

private lemma capNatAux_eq (L : ℕ) (bits : List Glyph) :
    ∀ acc : ℕ, capNatAux L (min (L + 1) acc) bits =
      min (L + 1) (List.foldl (fun a g => 2 * a + if isOne g then 1 else 0) acc bits) := by
  induction bits with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    simp only [capNatAux, List.foldl_cons]
    have hmin : min (L + 1) (2 * min (L + 1) acc + if isOne g then 1 else 0) =
        min (L + 1) (2 * acc + if isOne g then 1 else 0) := by
      cases isOne g <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    rw [hmin]
    exact ih (2 * acc + if isOne g then 1 else 0)

private lemma capNat_eq (L : ℕ) (bits : List Glyph) :
    capNat L bits = min (L + 1) (natOfBits bits) := by
  have h := capNatAux_eq L bits 0
  have h0 : min (L + 1) 0 = 0 := Nat.min_eq_right (Nat.zero_le _)
  rw [h0] at h
  exact h

private lemma natAbs_intOfNat (m : ℕ) : Int.natAbs (intOfNat m) = (m + 1) / 2 := by
  unfold intOfNat
  split_ifs with h
  · change m / 2 = (m + 1) / 2; omega
  · change m / 2 + 1 = (m + 1) / 2; omega

private lemma evenUp_eq (m : ℕ) : evenUp m = 2 * ((m + 1) / 2) := by
  unfold evenUp
  split_ifs with h <;> omega

private lemma lt_sq_evenUp_iff (L m : ℕ) :
    Nat.sqrt L / 2 < (m + 1) / 2 ↔ L < (evenUp (min (L + 1) m)) ^ 2 := by
  have h1 : Nat.sqrt L / 2 < (m + 1) / 2 ↔ Nat.sqrt L < 2 * ((m + 1) / 2) := by omega
  have h2 : Nat.sqrt L < 2 * ((m + 1) / 2) ↔ L < (2 * ((m + 1) / 2)) ^ 2 := by
    rw [Nat.sqrt_lt']
  rw [h1, h2, ← evenUp_eq]
  by_cases hm : m ≤ L + 1
  · rw [min_eq_right hm]
  · rw [min_eq_left (by omega)]
    have hge1 : L + 1 ≤ evenUp m := by unfold evenUp; split_ifs <;> omega
    have hge2 : L + 1 ≤ evenUp (L + 1) := by unfold evenUp; split_ifs <;> omega
    have hlt1 : L < (evenUp m) ^ 2 := by nlinarith
    have hlt2 : L < (evenUp (L + 1)) ^ 2 := by nlinarith
    exact ⟨fun _ => hlt2, fun _ => hlt1⟩

private lemma exit_cond_iff (L : ℕ) (xBits yBits : List Glyph) :
    (Nat.sqrt L / 2 < OMA.S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))) ↔
      (L < (evenUp (capNat L xBits)) ^ 2 ∨ L < (evenUp (capNat L yBits)) ^ 2) := by
  simp only [OMA.S_mo_361935.dist, zero_sub, Int.natAbs_neg, natAbs_intOfNat, lt_max_iff,
    capNat_eq, lt_sq_evenUp_iff]

private def glyphToFin : Glyph → Fin 4
  | .zero => 0
  | .one => 1
  | .coordSep => 2
  | .wordSep => 3

private def finToGlyph : Fin 4 → Glyph
  | ⟨0, _⟩ => .zero
  | ⟨1, _⟩ => .one
  | ⟨2, _⟩ => .coordSep
  | ⟨3, _⟩ => .wordSep

private def glyphEquivFin : Glyph ≃ Fin 4 where
  toFun := glyphToFin
  invFun := finToGlyph
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

local instance instFintypeGlyph : Fintype Glyph :=
  Fintype.ofEquiv (Fin 4) glyphEquivFin.symm

private inductive K where
  | kIn
  | kGrid
  | kAng
  | kBits
  | kLen
  | kLenC
  | kM
  | kM2
  | kCnt
  | kYR
deriving DecidableEq

private def kToFin : K → Fin 10
  | .kIn => 0
  | .kGrid => 1
  | .kAng => 2
  | .kBits => 3
  | .kLen => 4
  | .kLenC => 5
  | .kM => 6
  | .kM2 => 7
  | .kCnt => 8
  | .kYR => 9

private def finToK : Fin 10 → K
  | ⟨0, _⟩ => .kIn
  | ⟨1, _⟩ => .kGrid
  | ⟨2, _⟩ => .kAng
  | ⟨3, _⟩ => .kBits
  | ⟨4, _⟩ => .kLen
  | ⟨5, _⟩ => .kLenC
  | ⟨6, _⟩ => .kM
  | ⟨7, _⟩ => .kM2
  | ⟨8, _⟩ => .kCnt
  | ⟨9, _⟩ => .kYR

private def kEquivFin : K ≃ Fin 10 where
  toFun := kToFin
  invFun := finToK
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

local instance instFintypeK : Fintype K :=
  Fintype.ofEquiv (Fin 10) kEquivFin.symm

private def Γ : K → Type
  | .kIn => Glyph
  | .kGrid => Glyph
  | .kAng => Glyph
  | .kBits => Glyph
  | .kLen => Unit
  | .kLenC => Unit
  | .kM => Unit
  | .kM2 => Unit
  | .kCnt => Unit
  | .kYR => Glyph

local instance instFintypeΓ : ∀ k : K, Fintype (Γ k)
  | .kIn => instFintypeGlyph
  | .kGrid => instFintypeGlyph
  | .kAng => instFintypeGlyph
  | .kBits => instFintypeGlyph
  | .kLen => inferInstanceAs (Fintype Unit)
  | .kLenC => inferInstanceAs (Fintype Unit)
  | .kM => inferInstanceAs (Fintype Unit)
  | .kM2 => inferInstanceAs (Fintype Unit)
  | .kCnt => inferInstanceAs (Fintype Unit)
  | .kYR => instFintypeGlyph

private inductive Lab where
  | parseGrid
  | parseAng
  | clearIn
  | revAngToIn
  | splitXY
  | revXToIn
  | bitLoop
  | copyL1
  | copyL2
  | dblM
  | moveM2toM
  | clearLenC1
  | evenLoop
  | evenMove
  | sqCopyL1
  | sqCopyL2
  | sqOuter
  | sqInner
  | sqRestore
  | clearSqM
  | clearSqM2
  | clearSqCnt
  | clearSqLC
  | afterCoord
  | revYToIn
  | clearLenFinal
  | exitClearGrid
  | exitRevAng
  | stayRevAng
  | stayRevGrid
  | finish
deriving DecidableEq

private def labList : List Lab :=
  [.parseGrid, .parseAng, .clearIn, .revAngToIn, .splitXY, .revXToIn,
   .bitLoop, .copyL1, .copyL2, .dblM, .moveM2toM, .clearLenC1,
   .evenLoop, .evenMove, .sqCopyL1, .sqCopyL2, .sqOuter, .sqInner, .sqRestore,
   .clearSqM, .clearSqM2, .clearSqCnt, .clearSqLC, .afterCoord, .revYToIn,
   .clearLenFinal, .exitClearGrid, .exitRevAng, .stayRevAng, .stayRevGrid, .finish]

local instance instFintypeLab : Fintype Lab where
  elems := labList.toFinset
  complete l := by cases l <;> decide

private abbrev Reg := Option Glyph × Bool × Bool × Bool

private def initReg : Reg := (none, false, false, false)

private def setG (r : Reg) (g : Option Glyph) : Reg := (g, r.2.1, r.2.2.1, r.2.2.2)
private def setFlag (r : Reg) (b : Bool) : Reg := (r.1, b, r.2.2.1, r.2.2.2)
private def setPhase (r : Reg) (b : Bool) : Reg := (r.1, r.2.1, b, r.2.2.2)
private def setExit (r : Reg) (b : Bool) : Reg := (r.1, r.2.1, r.2.2.1, b)

open Turing.TM2.Stmt

private def prog : Lab → Turing.TM2.Stmt Γ Lab Reg
  | .parseGrid =>
    pop .kIn setG
      (branch (fun r => r.1.isSome)
        (branch (fun r => isNotWordSep (r.1.getD Glyph.zero))
          (push .kGrid (fun r => r.1.getD Glyph.zero)
            (push .kLen (fun _ => ()) (goto (fun _ => .parseGrid))))
          (goto (fun _ => .parseAng)))
        (goto (fun _ => .revAngToIn)))
  | .parseAng =>
    pop .kIn setG
      (branch (fun r => r.1.isSome)
        (branch (fun r => isNotWordSep (r.1.getD Glyph.zero))
          (push .kAng (fun r => r.1.getD Glyph.zero) (goto (fun _ => .parseAng)))
          (goto (fun _ => .clearIn)))
        (goto (fun _ => .revAngToIn)))
  | .clearIn =>
    pop .kIn setG
      (branch (fun r => r.1.isSome)
        (goto (fun _ => .clearIn))
        (goto (fun _ => .revAngToIn)))
  | .revAngToIn =>
    pop .kAng setG
      (branch (fun r => r.1.isSome)
        (push .kIn (fun r => r.1.getD Glyph.zero) (goto (fun _ => .revAngToIn)))
        (load (fun r => setFlag r false) (goto (fun _ => .splitXY))))
  | .splitXY =>
    pop .kIn setG
      (branch (fun r => r.1.isSome)
        (push .kAng (fun r => r.1.getD Glyph.zero)
          (branch (fun r => r.2.1)
            (push .kYR (fun r => r.1.getD Glyph.zero) (goto (fun _ => .splitXY)))
            (branch (fun r => isNotCoordSep (r.1.getD Glyph.zero))
              (push .kBits (fun r => r.1.getD Glyph.zero) (goto (fun _ => .splitXY)))
              (load (fun r => setFlag r true) (goto (fun _ => .splitXY))))))
        (goto (fun _ => .revXToIn)))
  | .revXToIn =>
    pop .kBits setG
      (branch (fun r => r.1.isSome)
        (push .kIn (fun r => r.1.getD Glyph.zero) (goto (fun _ => .revXToIn)))
        (goto (fun _ => .bitLoop)))
  | .bitLoop =>
    pop .kIn setG
      (branch (fun r => r.1.isSome)
        (load (fun r => setFlag r (isOne (r.1.getD Glyph.zero))) (goto (fun _ => .copyL1)))
        (load (fun r => setFlag r false) (goto (fun _ => .evenLoop))))
  | .copyL1 =>
    pop .kLen (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kLenC (fun _ => ()) (push .kCnt (fun _ => ()) (goto (fun _ => .copyL1))))
        (push .kLenC (fun _ => ()) (goto (fun _ => .copyL2))))
  | .copyL2 =>
    pop .kCnt (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kLen (fun _ => ()) (goto (fun _ => .copyL2)))
        (goto (fun _ => .dblM)))
  | .dblM =>
    pop .kM (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (pop .kLenC (fun r o => setG r (if o.isSome then some Glyph.one else none))
          (branch (fun r => r.1.isSome)
            (push .kM2 (fun _ => ())
              (pop .kLenC (fun r o => setG r (if o.isSome then some Glyph.one else none))
                (branch (fun r => r.1.isSome)
                  (push .kM2 (fun _ => ()) (goto (fun _ => .dblM)))
                  (goto (fun _ => .dblM)))))
            (goto (fun _ => .dblM))))
        (branch (fun r => r.2.1)
          (pop .kLenC (fun r o => setG r (if o.isSome then some Glyph.one else none))
            (branch (fun r => r.1.isSome)
              (push .kM2 (fun _ => ()) (goto (fun _ => .moveM2toM)))
              (goto (fun _ => .moveM2toM))))
          (goto (fun _ => .moveM2toM))))
  | .moveM2toM =>
    pop .kM2 (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kM (fun _ => ()) (goto (fun _ => .moveM2toM)))
        (goto (fun _ => .clearLenC1)))
  | .clearLenC1 =>
    pop .kLenC (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (goto (fun _ => .clearLenC1))
        (goto (fun _ => .bitLoop)))
  | .evenLoop =>
    pop .kM (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kM2 (fun _ => ()) (push .kCnt (fun _ => ())
          (load (fun r => setFlag r (!r.2.1)) (goto (fun _ => .evenLoop)))))
        (branch (fun r => r.2.1)
          (push .kM2 (fun _ => ()) (push .kCnt (fun _ => ()) (goto (fun _ => .evenMove))))
          (goto (fun _ => .evenMove))))
  | .evenMove =>
    pop .kM2 (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kM (fun _ => ()) (goto (fun _ => .evenMove)))
        (goto (fun _ => .sqCopyL1)))
  | .sqCopyL1 =>
    pop .kLen (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kLenC (fun _ => ()) (push .kM2 (fun _ => ()) (goto (fun _ => .sqCopyL1))))
        (goto (fun _ => .sqCopyL2)))
  | .sqCopyL2 =>
    pop .kM2 (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kLen (fun _ => ()) (goto (fun _ => .sqCopyL2)))
        (goto (fun _ => .sqOuter)))
  | .sqOuter =>
    pop .kCnt (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (goto (fun _ => .sqInner))
        (goto (fun _ => .clearSqM)))
  | .sqInner =>
    pop .kM (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kM2 (fun _ => ())
          (pop .kLenC (fun r o => setG r (if o.isSome then some Glyph.one else none))
            (branch (fun r => r.1.isSome)
              (goto (fun _ => .sqInner))
              (load (fun r => setExit r true) (goto (fun _ => .clearSqM))))))
        (goto (fun _ => .sqRestore)))
  | .sqRestore =>
    pop .kM2 (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (push .kM (fun _ => ()) (goto (fun _ => .sqRestore)))
        (goto (fun _ => .sqOuter)))
  | .clearSqM =>
    pop .kM (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome) (goto (fun _ => .clearSqM)) (goto (fun _ => .clearSqM2)))
  | .clearSqM2 =>
    pop .kM2 (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome) (goto (fun _ => .clearSqM2)) (goto (fun _ => .clearSqCnt)))
  | .clearSqCnt =>
    pop .kCnt (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome) (goto (fun _ => .clearSqCnt)) (goto (fun _ => .clearSqLC)))
  | .clearSqLC =>
    pop .kLenC (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome) (goto (fun _ => .clearSqLC)) (goto (fun _ => .afterCoord)))
  | .afterCoord =>
    branch (fun r => r.2.2.1)
      (goto (fun _ => .clearLenFinal))
      (load (fun r => setPhase r true) (goto (fun _ => .revYToIn)))
  | .revYToIn =>
    pop .kYR setG
      (branch (fun r => r.1.isSome)
        (push .kIn (fun r => r.1.getD Glyph.zero) (goto (fun _ => .revYToIn)))
        (goto (fun _ => .bitLoop)))
  | .clearLenFinal =>
    pop .kLen (fun r o => setG r (if o.isSome then some Glyph.one else none))
      (branch (fun r => r.1.isSome)
        (goto (fun _ => .clearLenFinal))
        (branch (fun r => r.2.2.2)
          (goto (fun _ => .exitClearGrid))
          (goto (fun _ => .stayRevAng))))
  | .exitClearGrid =>
    pop .kGrid setG
      (branch (fun r => r.1.isSome)
        (goto (fun _ => .exitClearGrid))
        (goto (fun _ => .exitRevAng)))
  | .exitRevAng =>
    pop .kAng setG
      (branch (fun r => r.1.isSome)
        (push .kIn (fun r => r.1.getD Glyph.zero) (goto (fun _ => .exitRevAng)))
        (push .kIn (fun _ => Glyph.coordSep) (goto (fun _ => .finish))))
  | .stayRevAng =>
    pop .kAng setG
      (branch (fun r => r.1.isSome)
        (push .kIn (fun r => r.1.getD Glyph.zero) (goto (fun _ => .stayRevAng)))
        (push .kIn (fun _ => Glyph.wordSep) (goto (fun _ => .stayRevGrid))))
  | .stayRevGrid =>
    pop .kGrid setG
      (branch (fun r => r.1.isSome)
        (push .kIn (fun r => r.1.getD Glyph.zero) (goto (fun _ => .stayRevGrid)))
        (goto (fun _ => .finish)))
  | .finish =>
    load (fun _ => initReg) halt

private def tm : FinTM2 where
  K := K
  k₀ := .kIn
  k₁ := .kIn
  Γ := Γ
  Λ := Lab
  main := .parseGrid
  σ := Reg
  initialState := initReg
  m := prog

private def mkStk (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) : ∀ k : K, List (Γ k)
  | .kIn => sIn
  | .kGrid => sGrid
  | .kAng => sAng
  | .kBits => sBits
  | .kLen => sLen
  | .kLenC => sLenC
  | .kM => sM
  | .kM2 => sM2
  | .kCnt => sCnt
  | .kYR => sYR

private def cfg (l : Option Lab) (r : Reg)
    (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) : tm.Cfg :=
  ⟨l, r, mkStk sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR⟩

private lemma upd_kIn (a a' b c d : List Glyph) (e f g h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kIn a' = mkStk a' b c d e f g h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kGrid (a b b' c d : List Glyph) (e f g h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kGrid b' = mkStk a b' c d e f g h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kAng (a b c c' d : List Glyph) (e f g h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kAng c' = mkStk a b c' d e f g h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kBits (a b c d d' : List Glyph) (e f g h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kBits d' = mkStk a b c d' e f g h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kLen (a b c d : List Glyph) (e e' f g h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kLen e' = mkStk a b c d e' f g h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kLenC (a b c d : List Glyph) (e f f' g h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kLenC f' = mkStk a b c d e f' g h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kM (a b c d : List Glyph) (e f g g' h i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kM g' = mkStk a b c d e f g' h i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kM2 (a b c d : List Glyph) (e f g h h' i : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kM2 h' = mkStk a b c d e f g h' i j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kCnt (a b c d : List Glyph) (e f g h i i' : List Unit) (j : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kCnt i' = mkStk a b c d e f g h i' j := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private lemma upd_kYR (a b c d : List Glyph) (e f g h i : List Unit) (j j' : List Glyph) :
    Function.update (mkStk a b c d e f g h i j) .kYR j' = mkStk a b c d e f g h i j' := by
  funext k; cases k <;> simp [Function.update, mkStk] <;> rfl

private abbrev Ev (a : tm.Cfg) (b : Option tm.Cfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime tm.step a b m)

private lemma step_cfg (l : Lab) (r : Reg)
    (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) :
    tm.step (cfg (some l) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
      some (@TM2.stepAux K Γ Lab Reg instDecidableEqK (prog l) r
        (mkStk sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)) := rfl

private lemma evals_one {a b : tm.Cfg} (h : tm.step a = some b) :
    Ev a (some b) 1 :=
  ⟨⟨⟨1, h⟩, le_refl 1⟩⟩

private lemma evals_mono {a : tm.Cfg} {b : Option tm.Cfg} {m₁ m₂ : ℕ}
    (h : Ev a b m₁) (hle : m₁ ≤ m₂) :
    Ev a b m₂ :=
  h.map fun e => ⟨e.toEvalsTo, le_trans e.steps_le_m hle⟩

private lemma evals_trans {a b : tm.Cfg} {c : Option tm.Cfg} {m₁ m₂ : ℕ}
    (h1 : Ev a (some b) m₁) (h2 : Ev b c m₂) :
    Ev a c (m₂ + m₁) :=
  h1.elim fun e1 => h2.map fun e2 => EvalsToInTime.trans tm.step m₁ m₂ a b c e1 e2

private lemma evals_step {a b : tm.Cfg} {c : Option tm.Cfg} {m : ℕ}
    (h1 : tm.step a = some b) (h2 : Ev b c m) :
    Ev a c (m + 1) :=
  evals_trans (evals_one h1) h2

private lemma initList_eq (v : List Glyph) :
    initList tm v = cfg (some .parseGrid) initReg v [] [] [] [] [] [] [] [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_eq (out : List Glyph) :
    haltList tm out = cfg none initReg out [] [] [] [] [] [] [] [] [] := by
  unfold haltList cfg
  congr 1
  funext k
  cases k <;> rfl

private lemma run_clearIn (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .clearIn) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)
        (some (cfg (some .revAngToIn) r' [] sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR))
        (sIn.length + 1) := by
  induction sIn generalizing r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hstep : tm.step (cfg (some .clearIn) r (g :: gs) sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
        some (cfg (some .clearIn) (setG r (some g)) gs sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (setG r (some g))
    exact ⟨r', hr', evals_step hstep hev⟩

private lemma run_parseAng (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .parseAng) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)
        (some (cfg (some .revAngToIn) r' [] sGrid ((sIn.takeWhile isNotWordSep).reverse ++ sAng)
          sBits sLen sLenC sM sM2 sCnt sYR))
        (sIn.length + 2) := by
  induction sIn generalizing sAng r with
  | nil =>
    refine ⟨setG r none, rfl, evals_mono (evals_one ?_) (by omega)⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    by_cases hg : isNotWordSep g = true
    · have hstep : tm.step (cfg (some .parseAng) r (g :: gs) sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
          some (cfg (some .parseAng) (setG r (some g)) gs sGrid (g :: sAng) sBits sLen sLenC sM sM2 sCnt sYR) := by
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, upd_kAng, setG, hg, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := ih (g :: sAng) (setG r (some g))
      refine ⟨r', hr', ?_⟩
      have htw : ((g :: gs).takeWhile isNotWordSep).reverse ++ sAng =
          (gs.takeWhile isNotWordSep).reverse ++ (g :: sAng) := by
        simp [List.takeWhile_cons, hg, List.reverse_cons]
      rw [htw]
      exact evals_mono (evals_step hstep hev) (by simp)
    · have hgf : isNotWordSep g = false := Bool.eq_false_iff.mpr hg
      have hstep : tm.step (cfg (some .parseAng) r (g :: gs) sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
          some (cfg (some .clearIn) (setG r (some g)) gs sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) := by
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, hgf, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := run_clearIn gs sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR (setG r (some g))
      refine ⟨r', hr', ?_⟩
      have htw : ((g :: gs).takeWhile isNotWordSep).reverse ++ sAng = sAng := by
        simp [List.takeWhile_cons, hgf]
      rw [htw]
      exact evals_mono (evals_step hstep hev) (by simp)

private lemma run_parseGrid (v sGrid : List Glyph) (sLen : List Unit) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .parseGrid) r v sGrid [] [] sLen [] [] [] [] [])
        (some (cfg (some .revAngToIn) r' []
          ((v.takeWhile isNotWordSep).reverse ++ sGrid)
          (((v.dropWhile isNotWordSep).drop 1).takeWhile isNotWordSep).reverse
          [] (List.replicate (v.takeWhile isNotWordSep).length () ++ sLen) [] [] [] [] []))
        (v.length + 3) := by
  induction v generalizing sGrid sLen r with
  | nil =>
    refine ⟨setG r none, rfl, evals_mono (evals_one ?_) (by omega)⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    by_cases hg : isNotWordSep g = true
    · have hstep : tm.step (cfg (some .parseGrid) r (g :: gs) sGrid [] [] sLen [] [] [] [] []) =
          some (cfg (some .parseGrid) (setG r (some g)) gs (g :: sGrid) [] [] (() :: sLen) [] [] [] [] []) := by
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, upd_kGrid, upd_kLen, setG, hg, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := ih (g :: sGrid) (() :: sLen) (setG r (some g))
      refine ⟨r', hr', ?_⟩
      have h1 : ((g :: gs).takeWhile isNotWordSep).reverse ++ sGrid =
          (gs.takeWhile isNotWordSep).reverse ++ (g :: sGrid) := by
        simp [List.takeWhile_cons, hg, List.reverse_cons]
      have h2 : ((g :: gs).dropWhile isNotWordSep).drop 1 = (gs.dropWhile isNotWordSep).drop 1 := by
        simp [List.dropWhile_cons, hg]
      have h3 : List.replicate ((g :: gs).takeWhile isNotWordSep).length () ++ sLen =
          List.replicate (gs.takeWhile isNotWordSep).length () ++ (() :: sLen) := by
        simp [List.takeWhile_cons, hg, List.replicate_succ', List.append_assoc]
      rw [h1, h2, h3]
      exact evals_mono (evals_step hstep hev) (by simp)
    · have hgf : isNotWordSep g = false := Bool.eq_false_iff.mpr hg
      have hstep : tm.step (cfg (some .parseGrid) r (g :: gs) sGrid [] [] sLen [] [] [] [] []) =
          some (cfg (some .parseAng) (setG r (some g)) gs sGrid [] [] sLen [] [] [] [] []) := by
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, hgf, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := run_parseAng gs sGrid [] [] sLen [] [] [] [] [] (setG r (some g))
      refine ⟨r', hr', ?_⟩
      have h1 : ((g :: gs).takeWhile isNotWordSep).reverse ++ sGrid = sGrid := by
        simp [List.takeWhile_cons, hgf]
      have h2 : ((g :: gs).dropWhile isNotWordSep).drop 1 = gs := by
        simp [List.dropWhile_cons, hgf]
      have h3 : List.replicate ((g :: gs).takeWhile isNotWordSep).length () ++ sLen = sLen := by
        simp [List.takeWhile_cons, hgf]
      rw [h1, h2, h3]
      simpa using evals_mono (evals_step hstep hev) (by simp)

private lemma run_revAngToIn (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2.1 = false ∧ r'.2.2 = r.2.2 ∧
      Ev
        (cfg (some .revAngToIn) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)
        (some (cfg (some .splitXY) r' (sAng.reverse ++ sIn) sGrid [] sBits sLen sLenC sM sM2 sCnt sYR))
        (sAng.length + 1) := by
  induction sAng generalizing sIn r with
  | nil =>
    refine ⟨setFlag (setG r none) false, rfl, rfl, evals_mono (evals_one ?_) (by simp)⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kAng, setG, setFlag, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hstep : tm.step (cfg (some .revAngToIn) r sIn sGrid (g :: gs) sBits sLen sLenC sM sM2 sCnt sYR) =
        some (cfg (some .revAngToIn) (setG r (some g)) (g :: sIn) sGrid gs sBits sLen sLenC sM sM2 sCnt sYR) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kAng, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', h1, h2, hev⟩ := ih (g :: sIn) (setG r (some g))
    refine ⟨r', h1, h2, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hstep hev

private lemma run_splitXY_true (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) (hflag : r.2.1 = true) :
    ∃ r' : Reg, r'.2.2 = r.2.2 ∧
      Ev
        (cfg (some .splitXY) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)
        (some (cfg (some .revXToIn) r' [] sGrid (sIn.reverse ++ sAng) sBits
          sLen sLenC sM sM2 sCnt (sIn.reverse ++ sYR)))
        (sIn.length + 1) := by
  induction sIn generalizing sAng sYR r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hstep : tm.step (cfg (some .splitXY) r (g :: gs) sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
        some (cfg (some .splitXY) (setG r (some g)) gs sGrid (g :: sAng) sBits sLen sLenC sM sM2 sCnt (g :: sYR)) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, upd_kAng, upd_kYR, setG, hflag, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (g :: sAng) (g :: sYR) (setG r (some g)) hflag
    refine ⟨r', hr', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hstep hev

private lemma run_splitXY_false (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) (hflag : r.2.1 = false) :
    ∃ r' : Reg, r'.2.2 = r.2.2 ∧
      Ev
        (cfg (some .splitXY) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)
        (some (cfg (some .revXToIn) r' [] sGrid (sIn.reverse ++ sAng)
          ((sIn.takeWhile isNotCoordSep).reverse ++ sBits)
          sLen sLenC sM sM2 sCnt (((sIn.dropWhile isNotCoordSep).drop 1).reverse ++ sYR)))
        (sIn.length + 1) := by
  induction sIn generalizing sAng sBits r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    by_cases hg : isNotCoordSep g = true
    · have hstep : tm.step (cfg (some .splitXY) r (g :: gs) sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
          some (cfg (some .splitXY) (setG r (some g)) gs sGrid (g :: sAng) (g :: sBits)
            sLen sLenC sM sM2 sCnt sYR) := by
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, upd_kAng, upd_kBits, setG, hflag, hg, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := ih (g :: sAng) (g :: sBits) (setG r (some g)) hflag
      refine ⟨r', hr', ?_⟩
      have h1 : (g :: gs).reverse ++ sAng = gs.reverse ++ (g :: sAng) := by simp
      have h2 : ((g :: gs).takeWhile isNotCoordSep).reverse ++ sBits =
          (gs.takeWhile isNotCoordSep).reverse ++ (g :: sBits) := by
        simp [List.takeWhile_cons, hg]
      have h3 : ((g :: gs).dropWhile isNotCoordSep).drop 1 = (gs.dropWhile isNotCoordSep).drop 1 := by
        simp [List.dropWhile_cons, hg]
      rw [h1, h2, h3]
      exact evals_step hstep hev
    · have hgf : isNotCoordSep g = false := Bool.eq_false_iff.mpr hg
      have hstep : tm.step (cfg (some .splitXY) r (g :: gs) sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR) =
          some (cfg (some .splitXY) (setFlag (setG r (some g)) true) gs sGrid (g :: sAng) sBits
            sLen sLenC sM sM2 sCnt sYR) := by
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, upd_kAng, setG, setFlag, hflag, hgf, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := run_splitXY_true gs sGrid (g :: sAng) sBits sLen sLenC sM sM2 sCnt sYR
        (setFlag (setG r (some g)) true) rfl
      refine ⟨r', hr', ?_⟩
      have h1 : (g :: gs).reverse ++ sAng = gs.reverse ++ (g :: sAng) := by simp
      have h2 : ((g :: gs).takeWhile isNotCoordSep).reverse ++ sBits = sBits := by
        simp [List.takeWhile_cons, hgf]
      have h3 : ((g :: gs).dropWhile isNotCoordSep).drop 1 = gs := by
        simp [List.dropWhile_cons, hgf]
      rw [h1, h2, h3]
      exact evals_step hstep hev

private lemma run_revXToIn (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .revXToIn) r sIn sGrid sAng sBits sLen sLenC sM sM2 sCnt sYR)
        (some (cfg (some .bitLoop) r' (sBits.reverse ++ sIn) sGrid sAng [] sLen sLenC sM sM2 sCnt sYR))
        (sBits.length + 1) := by
  induction sBits generalizing sIn r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kBits, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hstep : tm.step (cfg (some .revXToIn) r sIn sGrid sAng (g :: gs) sLen sLenC sM sM2 sCnt sYR) =
        some (cfg (some .revXToIn) (setG r (some g)) (g :: sIn) sGrid sAng gs sLen sLenC sM sM2 sCnt sYR) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kBits, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (g :: sIn) (setG r (some g))
    refine ⟨r', hr', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hstep hev

private lemma run_copyL1 (sIn sGrid sAng sBits : List Glyph)
    (a b c : ℕ) (sM sM2 : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .copyL1) r sIn sGrid sAng sBits (List.replicate a ()) (List.replicate b ()) sM sM2 (List.replicate c ()) sYR)
        (some (cfg (some .copyL2) r' sIn sGrid sAng sBits [] (List.replicate (a + b + 1) ()) sM sM2 (List.replicate (a + c) ()) sYR))
        (a + 1) := by
  induction a generalizing b c r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    have h1 : () :: List.replicate b () = List.replicate (b + 1) () := by
      rw [List.replicate_succ]
    simp only [List.replicate_zero, zero_add]
    rw [← h1]
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLen, upd_kLenC, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ a ih =>
    have hstep : tm.step (cfg (some .copyL1) r sIn sGrid sAng sBits
        (List.replicate (a + 1) ()) (List.replicate b ()) sM sM2 (List.replicate c ()) sYR) =
        some (cfg (some .copyL1) (setG r (some Glyph.one)) sIn sGrid sAng sBits
          (List.replicate a ()) (List.replicate (b + 1) ()) sM sM2 (List.replicate (c + 1) ()) sYR) := by
      have hb : () :: List.replicate b () = List.replicate (b + 1) () := by
        rw [List.replicate_succ]
      have hc : () :: List.replicate c () = List.replicate (c + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← hb, ← hc]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLen, upd_kLenC, upd_kCnt, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (b + 1) (c + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : a + (b + 1) + 1 = (a + 1) + b + 1 := by omega
    have h2 : a + (c + 1) = (a + 1) + c := by omega
    rw [h1, h2] at hev
    exact evals_step hstep hev

private lemma run_copyL2 (sIn sGrid sAng sBits : List Glyph)
    (a b c : ℕ) (sM sM2 : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .copyL2) r sIn sGrid sAng sBits (List.replicate a ()) (List.replicate b ()) sM sM2 (List.replicate c ()) sYR)
        (some (cfg (some .dblM) r' sIn sGrid sAng sBits (List.replicate (c + a) ()) (List.replicate b ()) sM sM2 [] sYR))
        (c + 1) := by
  induction c generalizing a r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kCnt, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ c ih =>
    have hstep : tm.step (cfg (some .copyL2) r sIn sGrid sAng sBits
        (List.replicate a ()) (List.replicate b ()) sM sM2 (List.replicate (c + 1) ()) sYR) =
        some (cfg (some .copyL2) (setG r (some Glyph.one)) sIn sGrid sAng sBits
          (List.replicate (a + 1) ()) (List.replicate b ()) sM sM2 (List.replicate c ()) sYR) := by
      have ha : () :: List.replicate a () = List.replicate (a + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← ha]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kCnt, upd_kLen, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (a + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : c + (a + 1) = (c + 1) + a := by omega
    rw [h1] at hev
    exact evals_step hstep hev

private lemma run_dblM (sIn sGrid sAng sBits : List Glyph)
    (sLen : List Unit) (rem m acc : ℕ) (sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      ∃ rem' : ℕ, rem' ≤ rem ∧
      Ev
        (cfg (some .dblM) r sIn sGrid sAng sBits sLen (List.replicate rem ()) (List.replicate m ()) (List.replicate acc ()) sCnt sYR)
        (some (cfg (some .moveM2toM) r' sIn sGrid sAng sBits sLen (List.replicate rem' ()) []
          (List.replicate (acc + min rem (2 * m + if r.2.1 then 1 else 0)) ()) sCnt sYR))
        (m + 1) := by
  induction m generalizing rem acc r with
  | zero =>
    by_cases hfl : r.2.1 = true
    · cases rem with
      | zero =>
        refine ⟨setG r none, rfl, 0, le_refl 0, evals_one ?_⟩
        rcases r with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hfl; subst hfl
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
        try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      | succ rem =>
        refine ⟨setG r (some Glyph.one), rfl, rem, Nat.le_succ rem, evals_one ?_⟩
        have hm : min (rem + 1) 1 = 1 := by omega
        simp only [mul_zero, zero_add, hfl, ↓reduceIte, hm]
        rcases r with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hfl; subst hfl
        rw [List.replicate_succ, List.replicate_succ]
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
        try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    · have hflf : r.2.1 = false := Bool.eq_false_iff.mpr hfl
      refine ⟨setG r none, rfl, rem, le_refl rem, evals_one ?_⟩
      rcases r with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hflf; subst hflf
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
      try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ m ih =>
    cases rem with
    | zero =>
      have hstep : tm.step (cfg (some .dblM) r sIn sGrid sAng sBits sLen [] (List.replicate (m + 1) ())
          (List.replicate acc ()) sCnt sYR) =
          some (cfg (some .dblM) (setG r none) sIn sGrid sAng sBits sLen [] (List.replicate m ())
            (List.replicate acc ()) sCnt sYR) := by
        rw [List.replicate_succ]
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
        try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', rem', hrem', hev⟩ := ih 0 acc (setG r none)
      refine ⟨r', hr', rem', hrem', ?_⟩
      simpa using evals_step hstep hev
    | succ rem1 =>
      cases rem1 with
      | zero =>
        have hstep : tm.step (cfg (some .dblM) r sIn sGrid sAng sBits sLen [()] (List.replicate (m + 1) ())
            (List.replicate acc ()) sCnt sYR) =
            some (cfg (some .dblM) (setG r none) sIn sGrid sAng sBits sLen [] (List.replicate m ())
              (List.replicate (acc + 1) ()) sCnt sYR) := by
          rw [List.replicate_succ, List.replicate_succ]
          rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
          try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
        obtain ⟨r', hr', rem', hrem', hev⟩ := ih 0 (acc + 1) (setG r none)
        refine ⟨r', hr', rem', by omega, ?_⟩
        have hm : acc + min 1 (2 * (m + 1) + if r.2.1 then 1 else 0) = acc + 1 + 0 := by
          cases r.2.1 <;> simp <;> omega
        rw [hm]
        simpa using evals_step hstep hev
      | succ rem2 =>
        have hstep : tm.step (cfg (some .dblM) r sIn sGrid sAng sBits sLen (List.replicate (rem2 + 2) ())
            (List.replicate (m + 1) ()) (List.replicate acc ()) sCnt sYR) =
            some (cfg (some .dblM) (setG r (some Glyph.one)) sIn sGrid sAng sBits sLen (List.replicate rem2 ())
              (List.replicate m ()) (List.replicate (acc + 2) ()) sCnt sYR) := by
          have hr1 : List.replicate (rem2 + 2) () = () :: () :: List.replicate rem2 () := by
            rw [List.replicate_succ, List.replicate_succ]
          rw [hr1, List.replicate_succ, show acc + 2 = (acc + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
          rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
          try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
        obtain ⟨r', hr', rem', hrem', hev⟩ := ih rem2 (acc + 2) (setG r (some Glyph.one))
        refine ⟨r', hr', rem', by omega, ?_⟩
        have hm : acc + 2 + min rem2 (2 * m + if r.2.1 then 1 else 0) =
            acc + min (rem2 + 2) (2 * (m + 1) + if r.2.1 then 1 else 0) := by
          cases r.2.1 <;> simp <;> omega
        rw [← hm]
        exact evals_step hstep hev

private lemma run_moveM2toM (sIn sGrid sAng sBits : List Glyph)
    (sLen sLenC : List Unit) (a b : ℕ) (sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .moveM2toM) r sIn sGrid sAng sBits sLen sLenC (List.replicate a ()) (List.replicate b ()) sCnt sYR)
        (some (cfg (some .clearLenC1) r' sIn sGrid sAng sBits sLen sLenC (List.replicate (b + a) ()) [] sCnt sYR))
        (b + 1) := by
  induction b generalizing a r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ b ih =>
    have hstep : tm.step (cfg (some .moveM2toM) r sIn sGrid sAng sBits sLen sLenC
        (List.replicate a ()) (List.replicate (b + 1) ()) sCnt sYR) =
        some (cfg (some .moveM2toM) (setG r (some Glyph.one)) sIn sGrid sAng sBits sLen sLenC
          (List.replicate (a + 1) ()) (List.replicate b ()) sCnt sYR) := by
      have ha : () :: List.replicate a () = List.replicate (a + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← ha]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, upd_kM, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (a + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : b + (a + 1) = (b + 1) + a := by omega
    rw [h1] at hev
    exact evals_step hstep hev

private lemma run_clearLenC1 (sIn sGrid sAng sBits : List Glyph)
    (sLen : List Unit) (rem : ℕ) (sM sM2 sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .clearLenC1) r sIn sGrid sAng sBits sLen (List.replicate rem ()) sM sM2 sCnt sYR)
        (some (cfg (some .bitLoop) r' sIn sGrid sAng sBits sLen [] sM sM2 sCnt sYR))
        (rem + 1) := by
  induction rem generalizing r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLenC, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ rem ih =>
    have hstep : tm.step (cfg (some .clearLenC1) r sIn sGrid sAng sBits sLen (List.replicate (rem + 1) ()) sM sM2 sCnt sYR) =
        some (cfg (some .clearLenC1) (setG r (some Glyph.one)) sIn sGrid sAng sBits sLen (List.replicate rem ()) sM sM2 sCnt sYR) := by
      rw [List.replicate_succ]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLenC, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (setG r (some Glyph.one))
    exact ⟨r', hr', evals_step hstep hev⟩

private lemma run_bitLoop (bits sGrid sAng : List Glyph) (L m : ℕ) (hm : m ≤ L + 1)
    (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2.1 = false ∧ r'.2.2 = r.2.2 ∧
      Ev
        (cfg (some .bitLoop) r bits sGrid sAng [] (List.replicate L ()) [] (List.replicate m ()) [] [] sYR)
        (some (cfg (some .evenLoop) r' [] sGrid sAng [] (List.replicate L ()) []
          (List.replicate (capNatAux L m bits) ()) [] [] sYR))
        (bits.length * (5 * L + 10) + 1) := by
  induction bits generalizing m r with
  | nil =>
    refine ⟨setFlag (setG r none) false, rfl, rfl, evals_mono (evals_one ?_) (by simp)⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, setFlag, capNatAux, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have h1 : tm.step (cfg (some .bitLoop) r (g :: gs) sGrid sAng [] (List.replicate L ()) []
        (List.replicate m ()) [] [] sYR) =
        some (cfg (some .copyL1) (setFlag (setG r (some g)) (isOne g)) gs sGrid sAng []
          (List.replicate L ()) [] (List.replicate m ()) [] [] sYR) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kIn, setG, setFlag, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    let r1 := setFlag (setG r (some g)) (isOne g)
    obtain ⟨r2, hr2, hev2⟩ := run_copyL1 gs sGrid sAng [] L 0 0 (List.replicate m ()) [] sYR r1
    obtain ⟨r3, hr3, hev3⟩ := run_copyL2 gs sGrid sAng [] 0 (L + 0 + 1) (L + 0) (List.replicate m ()) [] sYR r2
    obtain ⟨r4, hr4, rem', hrem', hev4⟩ := run_dblM gs sGrid sAng [] (List.replicate (L + 0 + 0) ()) (L + 0 + 1) m 0 [] sYR r3
    have hfl4 : r3.2.1 = isOne g := by
      have : r3.2 = r1.2 := hr3.trans hr2
      exact congrArg Prod.fst this
    let m' : ℕ := min (L + 1) (2 * m + if isOne g then 1 else 0)
    have hm'_eq : 0 + min (L + 0 + 1) (2 * m + if r3.2.1 then 1 else 0) = m' := by
      simp [m', hfl4]
    rw [hm'_eq] at hev4
    obtain ⟨r5, hr5, hev5⟩ := run_moveM2toM gs sGrid sAng [] (List.replicate (L + 0 + 0) ())
      (List.replicate rem' ()) 0 m' [] sYR r4
    obtain ⟨r6, hr6, hev6⟩ := run_clearLenC1 gs sGrid sAng [] (List.replicate (L + 0 + 0) ())
      rem' (List.replicate (m' + 0) ()) [] [] sYR r5
    have hm'_le : m' ≤ L + 1 := Nat.min_le_left _ _
    have hL0 : L + 0 + 0 = L := by omega
    have hm0 : m' + 0 = m' := by omega
    rw [hL0] at hev4 hev5 hev6
    rw [hm0] at hev6
    obtain ⟨r7, hr7f, hr7p, hev7⟩ := ih m' hm'_le r6
    have hr7_eq : r7.2.2 = r.2.2 := by
      have : r6.2 = r1.2 := hr6.trans (hr5.trans (hr4.trans (hr3.trans hr2)))
      rw [hr7p, congrArg Prod.snd this]
      rfl
    refine ⟨r7, hr7f, hr7_eq, ?_⟩
    have hchain := evals_step h1
      (evals_trans hev2
        (evals_trans hev3
          (evals_trans hev4
            (evals_trans hev5
              (evals_trans hev6 hev7)))))
    have hbound : gs.length * (5 * L + 10) + 1 + (rem' + 1) + (m' + 1) + (m + 1) + (L + 0 + 1) + (L + 1) + 1 ≤
        (g :: gs).length * (5 * L + 10) + 1 := by
      simp only [List.length_cons]
      have : rem' ≤ L + 1 := by omega
      nlinarith
    exact evals_mono hchain hbound

private lemma run_evenLoop (sGrid sAng : List Glyph) (sLen : List Unit) (m acc : ℕ)
    (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2.2 = r.2.2 ∧
      Ev
        (cfg (some .evenLoop) r [] sGrid sAng [] sLen [] (List.replicate m ()) (List.replicate acc ()) (List.replicate acc ()) sYR)
        (some (cfg (some .evenMove) r' [] sGrid sAng [] sLen [] []
          (List.replicate (acc + m + if (m % 2 == 1) != r.2.1 then 1 else 0) ())
          (List.replicate (acc + m + if (m % 2 == 1) != r.2.1 then 1 else 0) ()) sYR))
        (m + 1) := by
  induction m generalizing acc r with
  | zero =>
    by_cases hfl : r.2.1 = true
    · refine ⟨setG r none, rfl, evals_one ?_⟩
      have hif : ((0 % 2 == 1) != r.2.1) = true := by simp [hfl]
      simp only [add_zero, hif, ↓reduceIte, List.replicate_zero]
      rcases r with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hfl; subst hfl
      rw [List.replicate_succ]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, setG, cfg]
      apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk]
    · have hflf : r.2.1 = false := Bool.eq_false_iff.mpr hfl
      refine ⟨setG r none, rfl, evals_one ?_⟩
      rcases r with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hflf; subst hflf
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, setG, cfg]
      apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk]
  | succ m ih =>
    have hstep : tm.step (cfg (some .evenLoop) r [] sGrid sAng [] sLen [] (List.replicate (m + 1) ())
        (List.replicate acc ()) (List.replicate acc ()) sYR) =
        some (cfg (some .evenLoop) (setFlag (setG r (some Glyph.one)) (!r.2.1)) [] sGrid sAng [] sLen []
          (List.replicate m ()) (List.replicate (acc + 1) ()) (List.replicate (acc + 1) ()) sYR) := by
      have ha : () :: List.replicate acc () = List.replicate (acc + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← ha]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM, upd_kM2, upd_kCnt, setG, setFlag, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (acc + 1) (setFlag (setG r (some Glyph.one)) (!r.2.1))
    refine ⟨r', hr', ?_⟩
    have hpar : ((m % 2 == 1) != !r.2.1) = (((m + 1) % 2 == 1) != r.2.1) := by
      cases hr : r.2.1 <;> (have : m % 2 = 0 ∨ m % 2 = 1 := by omega) <;>
        rcases this with h | h <;> simp [h, Nat.add_mod]
    have hlen : acc + 1 + m + (if (m % 2 == 1) != !r.2.1 then 1 else 0) =
        acc + (m + 1) + (if ((m + 1) % 2 == 1) != r.2.1 then 1 else 0) := by
      rw [hpar]; omega
    dsimp only [setFlag, setG] at hev
    simp only [hpar, show acc + 1 + m = acc + (m + 1) by omega] at hev
    exact evals_step hstep hev

private lemma run_evenMove (sGrid sAng : List Glyph) (sLen : List Unit) (a b : ℕ) (sCnt : List Unit)
    (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .evenMove) r [] sGrid sAng [] sLen [] (List.replicate a ()) (List.replicate b ()) sCnt sYR)
        (some (cfg (some .sqCopyL1) r' [] sGrid sAng [] sLen [] (List.replicate (b + a) ()) [] sCnt sYR))
        (b + 1) := by
  induction b generalizing a r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ b ih =>
    have hstep : tm.step (cfg (some .evenMove) r [] sGrid sAng [] sLen []
        (List.replicate a ()) (List.replicate (b + 1) ()) sCnt sYR) =
        some (cfg (some .evenMove) (setG r (some Glyph.one)) [] sGrid sAng [] sLen []
          (List.replicate (a + 1) ()) (List.replicate b ()) sCnt sYR) := by
      have ha : () :: List.replicate a () = List.replicate (a + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← ha]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, upd_kM, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (a + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : b + (a + 1) = (b + 1) + a := by omega
    rw [h1] at hev
    exact evals_step hstep hev

private lemma run_sqCopyL1 (sGrid sAng : List Glyph) (a b c : ℕ) (sM sCnt : List Unit)
    (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .sqCopyL1) r [] sGrid sAng [] (List.replicate a ()) (List.replicate b ()) sM (List.replicate c ()) sCnt sYR)
        (some (cfg (some .sqCopyL2) r' [] sGrid sAng [] [] (List.replicate (a + b) ()) sM (List.replicate (a + c) ()) sCnt sYR))
        (a + 1) := by
  induction a generalizing b c r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLen, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ a ih =>
    have hstep : tm.step (cfg (some .sqCopyL1) r [] sGrid sAng []
        (List.replicate (a + 1) ()) (List.replicate b ()) sM (List.replicate c ()) sCnt sYR) =
        some (cfg (some .sqCopyL1) (setG r (some Glyph.one)) [] sGrid sAng []
          (List.replicate a ()) (List.replicate (b + 1) ()) sM (List.replicate (c + 1) ()) sCnt sYR) := by
      have hb : () :: List.replicate b () = List.replicate (b + 1) () := by
        rw [List.replicate_succ]
      have hc : () :: List.replicate c () = List.replicate (c + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← hb, ← hc]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLen, upd_kLenC, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (b + 1) (c + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : a + (b + 1) = (a + 1) + b := by omega
    have h2 : a + (c + 1) = (a + 1) + c := by omega
    rw [h1, h2] at hev
    exact evals_step hstep hev

private lemma run_sqCopyL2 (sGrid sAng : List Glyph) (a b c : ℕ) (sM sCnt : List Unit)
    (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .sqCopyL2) r [] sGrid sAng [] (List.replicate a ()) (List.replicate b ()) sM (List.replicate c ()) sCnt sYR)
        (some (cfg (some .sqOuter) r' [] sGrid sAng [] (List.replicate (c + a) ()) (List.replicate b ()) sM [] sCnt sYR))
        (c + 1) := by
  induction c generalizing a r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ c ih =>
    have hstep : tm.step (cfg (some .sqCopyL2) r [] sGrid sAng []
        (List.replicate a ()) (List.replicate b ()) sM (List.replicate (c + 1) ()) sCnt sYR) =
        some (cfg (some .sqCopyL2) (setG r (some Glyph.one)) [] sGrid sAng []
          (List.replicate (a + 1) ()) (List.replicate b ()) sM (List.replicate c ()) sCnt sYR) := by
      have ha : () :: List.replicate a () = List.replicate (a + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← ha]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, upd_kLen, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (a + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : c + (a + 1) = (c + 1) + a := by omega
    rw [h1] at hev
    exact evals_step hstep hev

private lemma run_clearSq (sGrid sAng : List Glyph) (sLen : List Unit)
    (a b c d : ℕ) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .clearSqM) r [] sGrid sAng [] sLen (List.replicate d ()) (List.replicate a ())
          (List.replicate b ()) (List.replicate c ()) sYR)
        (some (cfg (some .afterCoord) r' [] sGrid sAng [] sLen [] [] [] [] sYR))
        (a + b + c + d + 4) := by
  have hM : ∀ k r0, ∃ r1, r1.2 = r0.2 ∧
      Ev
        (cfg (some .clearSqM) r0 [] sGrid sAng [] sLen (List.replicate d ()) (List.replicate k ())
          (List.replicate b ()) (List.replicate c ()) sYR)
        (some (cfg (some .clearSqM2) r1 [] sGrid sAng [] sLen (List.replicate d ()) []
          (List.replicate b ()) (List.replicate c ()) sYR)) (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro r0; refine ⟨setG r0 none, rfl, evals_one ?_⟩
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    | succ k ih =>
      intro r0
      have hs : tm.step (cfg (some .clearSqM) r0 [] sGrid sAng [] sLen (List.replicate d ())
          (List.replicate (k + 1) ()) (List.replicate b ()) (List.replicate c ()) sYR) =
          some (cfg (some .clearSqM) (setG r0 (some Glyph.one)) [] sGrid sAng [] sLen
            (List.replicate d ()) (List.replicate k ()) (List.replicate b ()) (List.replicate c ()) sYR) := by
        rw [List.replicate_succ]; rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r1, hr1, hev⟩ := ih (setG r0 (some Glyph.one))
      exact ⟨r1, hr1, evals_step hs hev⟩
  have hM2 : ∀ k r0, ∃ r1, r1.2 = r0.2 ∧
      Ev
        (cfg (some .clearSqM2) r0 [] sGrid sAng [] sLen (List.replicate d ()) []
          (List.replicate k ()) (List.replicate c ()) sYR)
        (some (cfg (some .clearSqCnt) r1 [] sGrid sAng [] sLen (List.replicate d ()) [] []
          (List.replicate c ()) sYR)) (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro r0; refine ⟨setG r0 none, rfl, evals_one ?_⟩
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    | succ k ih =>
      intro r0
      have hs : tm.step (cfg (some .clearSqM2) r0 [] sGrid sAng [] sLen (List.replicate d ()) []
          (List.replicate (k + 1) ()) (List.replicate c ()) sYR) =
          some (cfg (some .clearSqM2) (setG r0 (some Glyph.one)) [] sGrid sAng [] sLen
            (List.replicate d ()) [] (List.replicate k ()) (List.replicate c ()) sYR) := by
        rw [List.replicate_succ]; rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r1, hr1, hev⟩ := ih (setG r0 (some Glyph.one))
      exact ⟨r1, hr1, evals_step hs hev⟩
  have hCnt : ∀ k r0, ∃ r1, r1.2 = r0.2 ∧
      Ev
        (cfg (some .clearSqCnt) r0 [] sGrid sAng [] sLen (List.replicate d ()) [] []
          (List.replicate k ()) sYR)
        (some (cfg (some .clearSqLC) r1 [] sGrid sAng [] sLen (List.replicate d ()) [] [] [] sYR)) (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro r0; refine ⟨setG r0 none, rfl, evals_one ?_⟩
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kCnt, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    | succ k ih =>
      intro r0
      have hs : tm.step (cfg (some .clearSqCnt) r0 [] sGrid sAng [] sLen (List.replicate d ()) [] []
          (List.replicate (k + 1) ()) sYR) =
          some (cfg (some .clearSqCnt) (setG r0 (some Glyph.one)) [] sGrid sAng [] sLen
            (List.replicate d ()) [] [] (List.replicate k ()) sYR) := by
        rw [List.replicate_succ]; rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kCnt, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r1, hr1, hev⟩ := ih (setG r0 (some Glyph.one))
      exact ⟨r1, hr1, evals_step hs hev⟩
  have hLC : ∀ k r0, ∃ r1, r1.2 = r0.2 ∧
      Ev
        (cfg (some .clearSqLC) r0 [] sGrid sAng [] sLen (List.replicate k ()) [] [] [] sYR)
        (some (cfg (some .afterCoord) r1 [] sGrid sAng [] sLen [] [] [] [] sYR)) (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro r0; refine ⟨setG r0 none, rfl, evals_one ?_⟩
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLenC, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    | succ k ih =>
      intro r0
      have hs : tm.step (cfg (some .clearSqLC) r0 [] sGrid sAng [] sLen (List.replicate (k + 1) ()) [] [] [] sYR) =
          some (cfg (some .clearSqLC) (setG r0 (some Glyph.one)) [] sGrid sAng [] sLen (List.replicate k ()) [] [] [] sYR) := by
        rw [List.replicate_succ]; rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLenC, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r1, hr1, hev⟩ := ih (setG r0 (some Glyph.one))
      exact ⟨r1, hr1, evals_step hs hev⟩
  obtain ⟨r1, hr1, hev1⟩ := hM a r
  obtain ⟨r2, hr2, hev2⟩ := hM2 b r1
  obtain ⟨r3, hr3, hev3⟩ := hCnt c r2
  obtain ⟨r4, hr4, hev4⟩ := hLC d r3
  refine ⟨r4, hr4.trans (hr3.trans (hr2.trans hr1)), ?_⟩
  exact evals_mono
    (evals_trans hev1
      (evals_trans hev2
        (evals_trans hev3 hev4)))
    (by omega)

private lemma run_sqRestore (sGrid sAng : List Glyph) (sLen sLenC : List Unit)
    (a b : ℕ) (sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .sqRestore) r [] sGrid sAng [] sLen sLenC (List.replicate a ()) (List.replicate b ()) sCnt sYR)
        (some (cfg (some .sqOuter) r' [] sGrid sAng [] sLen sLenC (List.replicate (b + a) ()) [] sCnt sYR))
        (b + 1) := by
  induction b generalizing a r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ b ih =>
    have hs : tm.step (cfg (some .sqRestore) r [] sGrid sAng [] sLen sLenC
        (List.replicate a ()) (List.replicate (b + 1) ()) sCnt sYR) =
        some (cfg (some .sqRestore) (setG r (some Glyph.one)) [] sGrid sAng [] sLen sLenC
          (List.replicate (a + 1) ()) (List.replicate b ()) sCnt sYR) := by
      have ha : () :: List.replicate a () = List.replicate (a + 1) () := by
        rw [List.replicate_succ]
      rw [List.replicate_succ, ← ha]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM2, upd_kM, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (a + 1) (setG r (some Glyph.one))
    refine ⟨r', hr', ?_⟩
    have h1 : b + (a + 1) = (b + 1) + a := by omega
    rw [h1] at hev
    exact evals_step hs hev

private lemma run_sqInner_ok (sGrid sAng : List Glyph) (sLen : List Unit)
    (rem t acc : ℕ) (hle : t ≤ rem) (sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .sqInner) r [] sGrid sAng [] sLen (List.replicate rem ()) (List.replicate t ()) (List.replicate acc ()) sCnt sYR)
        (some (cfg (some .sqRestore) r' [] sGrid sAng [] sLen (List.replicate (rem - t) ()) [] (List.replicate (t + acc) ()) sCnt sYR))
        (t + 1) := by
  induction t generalizing rem acc r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kM, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ t ih =>
    cases rem with
    | zero => omega
    | succ rem =>
      have hs : tm.step (cfg (some .sqInner) r [] sGrid sAng [] sLen (List.replicate (rem + 1) ())
          (List.replicate (t + 1) ()) (List.replicate acc ()) sCnt sYR) =
          some (cfg (some .sqInner) (setG r (some Glyph.one)) [] sGrid sAng [] sLen (List.replicate rem ())
            (List.replicate t ()) (List.replicate (acc + 1) ()) sCnt sYR) := by
        rw [List.replicate_succ, List.replicate_succ, List.replicate_succ]
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
        try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hr', hev⟩ := ih rem (acc + 1) (by omega) (setG r (some Glyph.one))
      refine ⟨r', hr', ?_⟩
      have h1 : rem - t = rem + 1 - (t + 1) := by omega
      have h2 : t + (acc + 1) = (t + 1) + acc := by omega
      rw [h1, h2] at hev
      exact evals_step hs hev

private lemma run_sqInner_fail (sGrid sAng : List Glyph) (sLen : List Unit)
    (rem t acc : ℕ) (hlt : rem < t) (sCnt : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2.2.1 = r.2.2.1 ∧ r'.2.2.2 = true ∧
      ∃ mRem m2Rem : ℕ, mRem + m2Rem = t + acc ∧
      Ev
        (cfg (some .sqInner) r [] sGrid sAng [] sLen (List.replicate rem ()) (List.replicate t ()) (List.replicate acc ()) sCnt sYR)
        (some (cfg (some .clearSqM) r' [] sGrid sAng [] sLen [] (List.replicate mRem ()) (List.replicate m2Rem ()) sCnt sYR))
        (rem + 1) := by
  induction rem generalizing t acc r with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      refine ⟨setExit (setG r none) true, rfl, rfl, t, acc + 1, by omega, evals_one ?_⟩
      rw [List.replicate_succ, List.replicate_succ]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, setExit, cfg]
      try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ rem ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hs : tm.step (cfg (some .sqInner) r [] sGrid sAng [] sLen (List.replicate (rem + 1) ())
          (List.replicate (t + 1) ()) (List.replicate acc ()) sCnt sYR) =
          some (cfg (some .sqInner) (setG r (some Glyph.one)) [] sGrid sAng [] sLen (List.replicate rem ())
            (List.replicate t ()) (List.replicate (acc + 1) ()) sCnt sYR) := by
        rw [List.replicate_succ, List.replicate_succ, List.replicate_succ]
        rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, Function.update, setG, cfg]
        try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
      obtain ⟨r', hp, he, mRem, m2Rem, hsum, hev⟩ := ih t (acc + 1) (by omega) (setG r (some Glyph.one))
      exact ⟨r', hp, he, mRem, m2Rem, by omega, evals_step hs hev⟩

private lemma run_sqOuter (sGrid sAng : List Glyph) (sLen : List Unit)
    (c t rem : ℕ) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2.2.1 = r.2.2.1 ∧ r'.2.2.2 = (r.2.2.2 || decide (rem < c * t)) ∧
      Ev
        (cfg (some .sqOuter) r [] sGrid sAng [] sLen (List.replicate rem ()) (List.replicate t ()) [] (List.replicate c ()) sYR)
        (some (cfg (some .afterCoord) r' [] sGrid sAng [] sLen [] [] [] [] sYR))
        (c * (2 * t + 3) + t + c + rem + 6) := by
  induction c generalizing rem r with
  | zero =>
    have hs : tm.step (cfg (some .sqOuter) r [] sGrid sAng [] sLen (List.replicate rem ())
        (List.replicate t ()) [] [] sYR) =
        some (cfg (some .clearSqM) (setG r none) [] sGrid sAng [] sLen (List.replicate rem ())
          (List.replicate t ()) [] [] sYR) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kCnt, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := run_clearSq sGrid sAng sLen t 0 0 rem sYR (setG r none)
    refine ⟨r', congrArg (fun x => x.2.1) hr', ?_, ?_⟩
    · have : r'.2.2.2 = r.2.2.2 := congrArg (fun x => x.2.2) hr'
      simp [this]
    · exact evals_mono (evals_step hs hev) (by omega)
  | succ c ih =>
    have hs : tm.step (cfg (some .sqOuter) r [] sGrid sAng [] sLen (List.replicate rem ())
        (List.replicate t ()) [] (List.replicate (c + 1) ()) sYR) =
        some (cfg (some .sqInner) (setG r (some Glyph.one)) [] sGrid sAng [] sLen (List.replicate rem ())
          (List.replicate t ()) [] (List.replicate c ()) sYR) := by
      rw [List.replicate_succ]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kCnt, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    by_cases hle : t ≤ rem
    · obtain ⟨r1, hr1, hev1⟩ := run_sqInner_ok sGrid sAng sLen rem t 0 hle (List.replicate c ()) sYR (setG r (some Glyph.one))
      have ht0 : t + 0 = t := by omega
      rw [ht0] at hev1
      obtain ⟨r2, hr2, hev2⟩ := run_sqRestore sGrid sAng sLen (List.replicate (rem - t) ()) 0 t (List.replicate c ()) sYR r1
      rw [ht0] at hev2
      obtain ⟨r3, hp3, he3, hev3⟩ := ih (rem - t) r2
      have h2eq : r2.2 = r.2 := hr2.trans hr1
      refine ⟨r3, by rw [hp3, congrArg (fun x => x.2.1) h2eq], ?_, ?_⟩
      · rw [he3, congrArg (fun x => x.2.2) h2eq]
        have hlt_iff : (rem - t < c * t) ↔ (rem < (c + 1) * t) := by
          have : (c + 1) * t = c * t + t := by ring
          omega
        simp [hlt_iff]
      · have hchain := evals_step hs
          (evals_trans hev1
            (evals_trans hev2 hev3))
        have hsub : rem - t + t = rem := Nat.sub_add_cancel hle
        have hbd : (c * (2 * t + 3) + t + c + (rem - t) + 6) + (t + 1) + (t + 1) + 1 ≤
            (c + 1) * (2 * t + 3) + t + (c + 1) + rem + 6 := by nlinarith
        exact evals_mono hchain hbd
    · have hlt : rem < t := by omega
      obtain ⟨r1, hp1, he1, mRem, m2Rem, hsum, hev1⟩ :=
        run_sqInner_fail sGrid sAng sLen rem t 0 hlt (List.replicate c ()) sYR (setG r (some Glyph.one))
      obtain ⟨r2, hr2, hev2⟩ := run_clearSq sGrid sAng sLen mRem m2Rem c 0 sYR r1
      refine ⟨r2, by rw [congrArg (fun x => x.2.1) hr2, hp1]; rfl, ?_, ?_⟩
      · have h2 : r2.2.2.2 = true := by rw [congrArg (fun x => x.2.2) hr2, he1]
        have hlt2 : rem < (c + 1) * t := by nlinarith
        simp [h2, hlt2]
      · have hchain := evals_step hs (evals_trans hev1 hev2)
        have hbd : (mRem + m2Rem + c + 0 + 4) + (rem + 1) + 1 ≤
            (c + 1) * (2 * t + 3) + t + (c + 1) + rem + 6 := by nlinarith
        exact evals_mono hchain hbd

private lemma run_coord (bits sGrid sAng : List Glyph) (L : ℕ) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2.2.1 = r.2.2.1 ∧
      r'.2.2.2 = (r.2.2.2 || decide (L < (evenUp (capNat L bits)) ^ 2)) ∧
      Ev
        (cfg (some .bitLoop) r bits sGrid sAng [] (List.replicate L ()) [] [] [] [] sYR)
        (some (cfg (some .afterCoord) r' [] sGrid sAng [] (List.replicate L ()) [] [] [] [] sYR))
        (bits.length * (5 * L + 10) + 2 * (L + 2) ^ 2 + 11 * L + 25) := by
  obtain ⟨r1, hfl1, hp1, hev1⟩ := run_bitLoop bits sGrid sAng L 0 (Nat.zero_le _) sYR r
  let m := capNat L bits
  have hm_eq : capNatAux L 0 bits = m := rfl
  rw [hm_eq] at hev1
  obtain ⟨r2, hp2, hev2⟩ := run_evenLoop sGrid sAng (List.replicate L ()) m 0 sYR r1
  let t := evenUp m
  have ht_eq : 0 + m + (if (m % 2 == 1) != r1.2.1 then 1 else 0) = t := by
    simp only [t, evenUp, hfl1, Bool.bne_false, zero_add]
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [ht_eq] at hev2
  obtain ⟨r3, hr3, hev3⟩ := run_evenMove sGrid sAng (List.replicate L ()) 0 t (List.replicate t ()) sYR r2
  have ht0 : t + 0 = t := by omega
  rw [ht0] at hev3
  obtain ⟨r4, hr4, hev4⟩ := run_sqCopyL1 sGrid sAng L 0 0 (List.replicate t ()) (List.replicate t ()) sYR r3
  obtain ⟨r5, hr5, hev5⟩ := run_sqCopyL2 sGrid sAng 0 (L + 0) (L + 0) (List.replicate t ()) (List.replicate t ()) sYR r4
  simp only [add_zero] at hev4 hev5
  obtain ⟨r6, hp6, he6, hev6⟩ := run_sqOuter sGrid sAng (List.replicate L ()) t t L sYR r5
  have h5_eq : r5.2.2 = r.2.2 := by
    have h53 : r5.2 = r2.2 := hr5.trans (hr4.trans hr3)
    rw [congrArg Prod.snd h53, hp2, hp1]
  have hm_le : m ≤ L + 1 := by dsimp only [m]; rw [capNat_eq]; exact Nat.min_le_left _ _
  have ht_le : t ≤ L + 2 := by simp only [t, evenUp]; split_ifs <;> omega
  refine ⟨r6, by rw [hp6, congrArg Prod.fst h5_eq], ?_, ?_⟩
  · rw [he6, congrArg Prod.snd h5_eq, sq]
  · have hchain := evals_trans hev1
      (evals_trans hev2
        (evals_trans hev3
          (evals_trans hev4
            (evals_trans hev5 hev6))))
    have hbd : (t * (2 * t + 3) + t + t + L + 6) + (L + 1) + (L + 1) + (t + 1) + (m + 1) +
        (bits.length * (5 * L + 10) + 1) ≤
        bits.length * (5 * L + 10) + 2 * (L + 2) ^ 2 + 11 * L + 25 := by nlinarith
    exact evals_mono hchain hbd

private lemma run_revYToIn (sIn sGrid sAng : List Glyph) (sLen : List Unit) (sYR : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .revYToIn) r sIn sGrid sAng [] sLen [] [] [] [] sYR)
        (some (cfg (some .bitLoop) r' (sYR.reverse ++ sIn) sGrid sAng [] sLen [] [] [] [] []))
        (sYR.length + 1) := by
  induction sYR generalizing sIn r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kYR, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hs : tm.step (cfg (some .revYToIn) r sIn sGrid sAng [] sLen [] [] [] [] (g :: gs)) =
        some (cfg (some .revYToIn) (setG r (some g)) (g :: sIn) sGrid sAng [] sLen [] [] [] [] gs) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kYR, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (g :: sIn) (setG r (some g))
    refine ⟨r', hr', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hs hev

private lemma run_clearLenFinal (sGrid sAng : List Glyph) (L : ℕ) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .clearLenFinal) r [] sGrid sAng [] (List.replicate L ()) [] [] [] [] [])
        (some (cfg (some (if r.2.2.2 then .exitClearGrid else .stayRevAng)) r' [] sGrid sAng [] [] [] [] [] [] []))
        (L + 1) := by
  induction L generalizing r with
  | zero =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    cases h : r.2.2.2 <;> (
      rcases r with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at h; subst h
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, setG, cfg]
      apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | succ L ih =>
    have hs : tm.step (cfg (some .clearLenFinal) r [] sGrid sAng [] (List.replicate (L + 1) ()) [] [] [] [] []) =
        some (cfg (some .clearLenFinal) (setG r (some Glyph.one)) [] sGrid sAng [] (List.replicate L ()) [] [] [] [] []) := by
      rw [List.replicate_succ]
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kLen, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (setG r (some Glyph.one))
    exact ⟨r', hr', evals_step hs hev⟩

private lemma run_exitClearGrid (sGrid sAng : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .exitClearGrid) r [] sGrid sAng [] [] [] [] [] [] [])
        (some (cfg (some .exitRevAng) r' [] [] sAng [] [] [] [] [] [] []))
        (sGrid.length + 1) := by
  induction sGrid generalizing r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kGrid, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hs : tm.step (cfg (some .exitClearGrid) r [] (g :: gs) sAng [] [] [] [] [] [] []) =
        some (cfg (some .exitClearGrid) (setG r (some g)) [] gs sAng [] [] [] [] [] [] []) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kGrid, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (setG r (some g))
    exact ⟨r', hr', evals_step hs hev⟩

private lemma run_exitRevAng (sIn sAng : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .exitRevAng) r sIn [] sAng [] [] [] [] [] [] [])
        (some (cfg (some .finish) r' (Glyph.coordSep :: (sAng.reverse ++ sIn)) [] [] [] [] [] [] [] [] []))
        (sAng.length + 1) := by
  induction sAng generalizing sIn r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kAng, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hs : tm.step (cfg (some .exitRevAng) r sIn [] (g :: gs) [] [] [] [] [] [] []) =
        some (cfg (some .exitRevAng) (setG r (some g)) (g :: sIn) [] gs [] [] [] [] [] [] []) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kAng, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (g :: sIn) (setG r (some g))
    refine ⟨r', hr', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hs hev

private lemma run_stayRevAng (sIn sGrid sAng : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .stayRevAng) r sIn sGrid sAng [] [] [] [] [] [] [])
        (some (cfg (some .stayRevGrid) r' (Glyph.wordSep :: (sAng.reverse ++ sIn)) sGrid [] [] [] [] [] [] [] []))
        (sAng.length + 1) := by
  induction sAng generalizing sIn r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kAng, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hs : tm.step (cfg (some .stayRevAng) r sIn sGrid (g :: gs) [] [] [] [] [] [] []) =
        some (cfg (some .stayRevAng) (setG r (some g)) (g :: sIn) sGrid gs [] [] [] [] [] [] []) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kAng, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (g :: sIn) (setG r (some g))
    refine ⟨r', hr', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hs hev

private lemma run_stayRevGrid (sIn sGrid : List Glyph) (r : Reg) :
    ∃ r' : Reg, r'.2 = r.2 ∧
      Ev
        (cfg (some .stayRevGrid) r sIn sGrid [] [] [] [] [] [] [] [])
        (some (cfg (some .finish) r' (sGrid.reverse ++ sIn) [] [] [] [] [] [] [] [] []))
        (sGrid.length + 1) := by
  induction sGrid generalizing sIn r with
  | nil =>
    refine ⟨setG r none, rfl, evals_one ?_⟩
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kGrid, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
  | cons g gs ih =>
    have hs : tm.step (cfg (some .stayRevGrid) r sIn (g :: gs) [] [] [] [] [] [] [] []) =
        some (cfg (some .stayRevGrid) (setG r (some g)) (g :: sIn) gs [] [] [] [] [] [] [] []) := by
      rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, upd_kGrid, upd_kIn, setG, cfg]; try (apply congrArg some; congr 1; funext k; cases k <;> simp [Function.update, mkStk])
    obtain ⟨r', hr', hev⟩ := ih (g :: sIn) (setG r (some g))
    refine ⟨r', hr', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using evals_step hs hev

private noncomputable def polyBound : Polynomial ℕ :=
  Polynomial.C 20 * (Polynomial.X + Polynomial.C 4) ^ 2

private lemma polyBound_eval (n : ℕ) : polyBound.eval n = 20 * (n + 4) ^ 2 := by
  simp [polyBound, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma length_takeWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.takeWhile_cons]
    split_ifs <;> simp <;> omega

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.dropWhile_cons]
    split_ifs <;> simp <;> omega

private lemma run_full (v : List Glyph) :
    Nonempty (TM2OutputsInTime tm v
      (some (
        let grid := v.takeWhile isNotWordSep
        let rest := (v.dropWhile isNotWordSep).drop 1
        let nextAngelEnc := rest.takeWhile isNotWordSep
        let s := Nat.sqrt grid.length
        let n := s / 2
        let xBits := nextAngelEnc.takeWhile isNotCoordSep
        let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
        let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
        if n < OMA.S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc
        else grid ++ Glyph.wordSep :: nextAngelEnc))
      (polyBound.eval v.length)) := by
  let grid := v.takeWhile isNotWordSep
  let rest := (v.dropWhile isNotWordSep).drop 1
  let nextAngelEnc := rest.takeWhile isNotWordSep
  let L := grid.length
  let xBits := nextAngelEnc.takeWhile isNotCoordSep
  let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
  have hL_le : L ≤ v.length := length_takeWhile_le _ v
  have hrest_le : rest.length ≤ v.length := by
    have h1 := length_dropWhile_le isNotWordSep v
    simp only [rest, List.length_drop]
    omega
  have hang_le : nextAngelEnc.length ≤ v.length :=
    (length_takeWhile_le _ rest).trans hrest_le
  have hx_le : xBits.length ≤ v.length :=
    (length_takeWhile_le _ nextAngelEnc).trans hang_le
  have hy_le : yBits.length ≤ v.length := by
    have h1 := length_dropWhile_le isNotCoordSep nextAngelEnc
    simp only [yBits, List.length_drop]
    omega
  obtain ⟨r1, hr1, hev1⟩ := run_parseGrid v [] [] initReg
  simp only [List.append_nil] at hev1
  obtain ⟨r2, hfl2, hp2, hev2⟩ := run_revAngToIn [] grid.reverse nextAngelEnc.reverse []
    (List.replicate L ()) [] [] [] [] [] r1
  simp only [List.reverse_reverse, List.append_nil] at hev2
  obtain ⟨r3, hp3, hev3⟩ := run_splitXY_false nextAngelEnc grid.reverse [] []
    (List.replicate L ()) [] [] [] [] [] r2 hfl2
  simp only [List.append_nil] at hev3
  obtain ⟨r4, hr4, hev4⟩ := run_revXToIn [] grid.reverse nextAngelEnc.reverse xBits.reverse
    (List.replicate L ()) [] [] [] [] yBits.reverse r3
  simp only [List.reverse_reverse, List.append_nil] at hev4
  obtain ⟨r5, hp5, he5, hev5⟩ := run_coord xBits grid.reverse nextAngelEnc.reverse L yBits.reverse r4
  have hr4_22 : r4.2.2 = (false, false) := by
    rw [congrArg Prod.snd hr4, hp3, hp2, congrArg Prod.snd hr1]; rfl
  have hp5_false : r5.2.2.1 = false := by rw [hp5, congrArg Prod.fst hr4_22]
  have hs_after1 : tm.step (cfg (some .afterCoord) r5 [] grid.reverse nextAngelEnc.reverse []
      (List.replicate L ()) [] [] [] [] yBits.reverse) =
      some (cfg (some .revYToIn) (setPhase r5 true) [] grid.reverse nextAngelEnc.reverse []
        (List.replicate L ()) [] [] [] [] yBits.reverse) := by
    rcases r5 with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hp5_false; subst hp5_false
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, setPhase, cfg]; rfl
  obtain ⟨r6, hr6, hev6⟩ := run_revYToIn [] grid.reverse nextAngelEnc.reverse (List.replicate L ())
    yBits.reverse (setPhase r5 true)
  simp only [List.reverse_reverse, List.append_nil] at hev6
  obtain ⟨r7, hp7, he7, hev7⟩ := run_coord yBits grid.reverse nextAngelEnc.reverse L [] r6
  have hr6_22 : r6.2.2 = (true, r5.2.2.2) := by
    rw [congrArg Prod.snd hr6]; rfl
  have hp7_true : r7.2.2.1 = true := by rw [hp7, congrArg Prod.fst hr6_22]
  have hs_after2 : tm.step (cfg (some .afterCoord) r7 [] grid.reverse nextAngelEnc.reverse []
      (List.replicate L ()) [] [] [] [] []) =
      some (cfg (some .clearLenFinal) r7 [] grid.reverse nextAngelEnc.reverse []
        (List.replicate L ()) [] [] [] [] []) := by
    rcases r7 with ⟨r0, r1, r2, r3⟩; simp only [Prod.mk.eta] at hp7_true; subst hp7_true
    rw [step_cfg]; simp [TM2.stepAux, Γ, prog, mkStk, cfg]; rfl
  obtain ⟨r8, hr8, hev8⟩ := run_clearLenFinal grid.reverse nextAngelEnc.reverse L r7
  have hex_val : r8.2.2.2 = (decide (L < (evenUp (capNat L xBits)) ^ 2) ||
      decide (L < (evenUp (capNat L yBits)) ^ 2)) := by
    rw [congrArg (fun x => x.2.2) hr8, he7, congrArg Prod.snd hr6_22, he5,
      congrArg Prod.snd hr4_22, Bool.false_or]
  have hex_iff : r8.2.2.2 = true ↔
      Nat.sqrt L / 2 < OMA.S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits)) := by
    rw [hex_val, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, exit_cond_iff]
  have htail : ∃ mTail : ℕ, mTail ≤ 2 * v.length + 3 ∧
      Ev
        (cfg (some (if r7.2.2.2 then .exitClearGrid else .stayRevAng)) r8 []
          grid.reverse nextAngelEnc.reverse [] [] [] [] [] [] [])
        (some (haltList tm (if Nat.sqrt L / 2 < OMA.S_mo_361935.dist (0, 0)
            (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
          then Glyph.coordSep :: nextAngelEnc
          else grid ++ Glyph.wordSep :: nextAngelEnc)))
        mTail := by
    have hr78 : r7.2.2.2 = r8.2.2.2 := (congrArg (fun x => x.2.2) hr8).symm
    rw [hr78]
    by_cases hcond : r8.2.2.2 = true
    · have hprop := hex_iff.mp hcond
      simp only [hcond, ↓reduceIte, hprop]
      obtain ⟨r9, _, hev9⟩ := run_exitClearGrid grid.reverse nextAngelEnc.reverse r8
      obtain ⟨r10, _, hev10⟩ := run_exitRevAng [] nextAngelEnc.reverse r9
      simp only [List.reverse_reverse, List.append_nil] at hev10
      have hfin : tm.step (cfg (some .finish) r10 (Glyph.coordSep :: nextAngelEnc) [] [] [] [] [] [] [] [] []) =
          some (haltList tm (Glyph.coordSep :: nextAngelEnc)) := by
        rw [step_cfg]
        simp only [prog, TM2.stepAux, haltList]
        congr 1
        congr 1
        funext k
        cases k <;> rfl
      refine ⟨(nextAngelEnc.reverse.length + 1) + (grid.reverse.length + 1) + 1, ?_, ?_⟩
      · simp only [List.length_reverse]; omega
      · exact evals_mono
          (evals_trans hev9
            (evals_trans hev10 (evals_one hfin)))
          (by omega)
    · have hcondf : r8.2.2.2 = false := Bool.eq_false_iff.mpr hcond
      have hprop : ¬ (Nat.sqrt L / 2 < OMA.S_mo_361935.dist (0, 0)
          (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))) := fun h => hcond (hex_iff.mpr h)
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte, hprop]
      obtain ⟨r9, _, hev9⟩ := run_stayRevAng [] grid.reverse nextAngelEnc.reverse r8
      simp only [List.reverse_reverse, List.append_nil] at hev9
      obtain ⟨r10, _, hev10⟩ := run_stayRevGrid (Glyph.wordSep :: nextAngelEnc) grid.reverse r9
      simp only [List.reverse_reverse] at hev10
      have hfin : tm.step (cfg (some .finish) r10 (grid ++ Glyph.wordSep :: nextAngelEnc) [] [] [] [] [] [] [] [] []) =
          some (haltList tm (grid ++ Glyph.wordSep :: nextAngelEnc)) := by
        rw [step_cfg]
        simp only [prog, TM2.stepAux, haltList]
        congr 1
        congr 1
        funext k
        cases k <;> rfl
      refine ⟨(grid.reverse.length + 1) + (nextAngelEnc.reverse.length + 1) + 1, ?_, ?_⟩
      · simp only [List.length_reverse]; omega
      · exact evals_mono
          (evals_trans hev9
            (evals_trans hev10 (evals_one hfin)))
          (by omega)
  obtain ⟨mTail, hmTail, hevTail⟩ := htail
  have hAll := evals_trans hev1
    (evals_trans hev2
      (evals_trans hev3
        (evals_trans hev4
          (evals_trans hev5
            (evals_step hs_after1
              (evals_trans hev6
                (evals_trans hev7
                  (evals_step hs_after2
                    (evals_trans hev8 hevTail)))))))))
  unfold TM2OutputsInTime
  rw [polyBound_eval]
  dsimp only [Option.map]
  have hinit : initList tm v = cfg (some .parseGrid) initReg v [] [] [] [] [] [] [] [] [] := by
    unfold initList cfg
    congr 1
    funext k
    cases k <;> rfl
  rw [hinit]
  exact evals_mono hAll (by simp only [List.length_reverse]; nlinarith)

end Mo361935H2

theorem OMA.solution : OMA.R_mo_361935_R1_H2_R1.H2 := by
  refine ⟨⟨⟨Mo361935H2.tm, Equiv.refl Glyph, Equiv.refl Glyph⟩, Mo361935H2.polyBound, ?_⟩⟩
  intro v
  have h := Classical.choice (Mo361935H2.run_full v)
  refine Eq.mp ?_ h
  congr 1
  · exact (List.map_id v).symm
  · congr 1
    dsimp only [Equiv.refl, Mo361935H2.tm, Mo361935H2.Γ]
    have hW : Mo361935H2.isNotWordSep = (fun g => match g with | Glyph.wordSep => false | _ => true) := rfl
    have hC : Mo361935H2.isNotCoordSep = (fun g => match g with | Glyph.coordSep => false | _ => true) := rfl
    have hO : Mo361935H2.isOne = (fun g => match g with | Glyph.one => true | _ => false) := rfl
    rw [show (List.map (id : Glyph → Glyph) _) = _ from List.map_id _]
    simp only [hW, hC, hO, Mo361935H2.natOfBits, Mo361935H2.intOfNat]
    rfl
