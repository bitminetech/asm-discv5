import ImportedProofs.Secp256k1Sign.Outcome

namespace Discv5.Imported.Secp256k1Sign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Secp256k1Verify (order halfOrder)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Mask a word without testing the prior contents of a selection slot. -/
def selectWord {width : Nat} (take : Bool) (old fresh : BitVec width) :=
  let mask := 0#width - BitVec.ofNat width take.toNat
  old ^^^ ((old ^^^ fresh) &&& mask)

theorem selectWord_eq {width : Nat} (take : Bool) (old fresh : BitVec width) :
    selectWord take old fresh = if take then fresh else old := by
  cases take <;> simp [selectWord,BitVec.neg_one_eq_allOnes,← BitVec.xor_assoc]

def low (s : Fn) : Nat :=
  (selectWord (decide (halfOrder < s.val)) (BitVec.ofNat 256 s.val)
    (BitVec.ofNat 256 (order - s.val))).toNat

theorem low_value (s : Fn) : low s = (if isLowS s.val then s else -s).val := by
  have h : halfOrder = Fn.modulus / 2 := by decide +kernel
  have bound : order < 2^256 := by decide +kernel
  have lt : s.val < order := s.isLt
  rw [low,selectWord_eq,isLowS,h]
  by_cases le : s.val ≤ Fn.modulus / 2
  · rw [if_pos (decide_eq_true le),if_neg (by simp [le]),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · have nz : s ≠ 0 := fun zero => le (by rw [zero]; exact Nat.zero_le _)
    rw [if_pos (decide_eq_true (Nat.lt_of_not_ge le)),if_neg (by simp [le]),neg_value _ nz,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl

/-- Two separate bits distinguish a terminal error from a retry.
    The saved scalars are opaque whenever the selected result is an error. -/
structure Slots where
  done : Bool
  failed : Bool
  r : BitVec 256
  s : BitVec 256

def Slots.matchesResult (a : Slots) : Option Raw → Prop
  | none => a.done = false
  | some (.error .unrecoverableNonce) => a.done = true ∧ a.failed = true
  | some (.error _) => False
  | some (.ok (r,s,_)) => a.done = true ∧ a.failed = false ∧
      a.r = BitVec.ofNat 256 r.val ∧ a.s = BitVec.ofNat 256 (low s)

def Slots.merge (a b : Slots) : Slots :=
  let save := !a.done && b.done
  ⟨a.done || b.done,(a.failed && !save) || (save && b.failed),
   selectWord save a.r b.r,selectWord save a.s b.s⟩

theorem Slots.merge_eq (a b : Slots) : a.merge b = if !a.done && b.done then b else a := by
  cases a with
  | mk done failed r s =>
    cases b with
    | mk present err u v =>
      cases done <;> cases present <;> simp [merge,selectWord_eq]

theorem Slots.merge_exact {a b : Slots} {x y : Option Raw}
    (left : a.matchesResult x) (right : b.matchesResult y) :
    (a.merge b).matchesResult (x.or y) := by
  have done {a : Slots} {r : Raw} (h : a.matchesResult (some r)) : a.done = true := by
    cases r with
    | ok t => obtain ⟨r,s,odd⟩ := t; exact h.1
    | error e => cases e <;> simp_all only [matchesResult]
  rw [merge_eq]
  cases x with
  | some value => simp only [done left, Bool.not_true,Bool.false_and]; exact left
  | none =>
    have h : a.done = false := left
    cases y with
    | none =>
      have j : b.done = false := right
      simp only [h,j,Bool.and_false]
      exact left
    | some value =>
      simp only [h,done right,Bool.not_false,Bool.and_self,if_true]
      exact right

def draw (d e : Fn) (t : Nat) : Slots :=
  let k := operand t
  let (x,_) := (Secp256k1PointMul.scalarMul Secp256k1Verify.generator k.val).getD (0,0)
  let r : Fn := Fin.ofNat _ x.val
  let s := modularCalls r.val d.val e.val k.val
  ⟨decide (admitted t) && decide (r.val ≠ 0) && decide (s ≠ 0),
    decide (order ≤ x.val),BitVec.ofNat 256 r.val,BitVec.ofNat 256 (low (Fin.ofNat _ s))⟩

theorem draw_exact (d e : Fn) (t : Nat) : (draw d e t).matchesResult (round d e t) := by
  unfold draw round
  dsimp only [fromCoordinates]
  split
  · rename_i valid
    rw [decide_eq_true valid,Bool.true_and]
    split
    · rename_i rejected
      rw [Slots.matchesResult]
      rcases rejected with z | z
      · rw [decide_eq_false (not_not.mpr z),Bool.false_and]
      · rw [decide_eq_false (not_not.mpr z),Bool.and_false]
    · rename_i nz
      have r := not_or.mp nz
      rw [decide_eq_true r.1,decide_eq_true r.2,Bool.and_self]
      split
      · rename_i fail
        exact ⟨rfl,decide_eq_true fail⟩
      · rename_i ok
        exact ⟨rfl,decide_eq_false ok,rfl,rfl⟩
  · rename_i rejected
    simp [Slots.matchesResult,rejected]

def carry (d e : Fn) : Nat → NonceState → Slots → Slots
  | 0, _, a => a
  | n+1, state, a =>
    let (t,next) := nonceNext state
    carry d e n (nonceReject next) (a.merge (draw d e t))

theorem carry_exact (d e : Fn) (n : Nat) (state : NonceState) (a : Slots)
    (picked : Option Raw) (ok : a.matchesResult picked) :
    (carry d e n state a).matchesResult (evaluate d e n state picked) := by
  induction n generalizing state a picked with
  | zero => exact ok
  | succ n ih =>
    rw [carry,evaluate]
    exact ih _ _ _ (Slots.merge_exact ok (draw_exact _ _ _))

theorem initial_contents (d : Fn) (hash : Vector UInt8 32) (valid : d ≠ 0)
    (a : Slots) (empty : a.done = false) :
    let e : Fn := Fin.ofNat _ (hashToInt hash)
    ∃ picked, (carry d e MAX_NONCES (nonceSeed d hash) a).matchesResult picked ∧
      normalize (finish picked) = Ecdsa.sign d hash := by
  exact ⟨_,carry_exact _ _ _ _ a none empty,evaluate_sign _ _ valid⟩

end Discv5.Imported.Secp256k1Sign
