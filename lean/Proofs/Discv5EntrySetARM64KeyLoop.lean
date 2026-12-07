import Proofs.Discv5EntrySetARM64ScanStep

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt)

set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

structure ScannedKeys (s : State) where
  left : List UInt8
  right : List UInt8
  leftBase : Address
  rightBase : Address
  leftSmall : left.length ≤ 16
  rightSmall : right.length ≤ 16
  leftByte : ∀ i (h : i < left.length),
    s.mem.read8 (leftBase + BitVec.ofNat 64 i) = left[i].toBitVec
  rightByte : ∀ i (h : i < right.length),
    s.mem.read8 (rightBase + BitVec.ofNat 64 i) = right[i].toBitVec
  leftRead : ∀ i < left.length, s.mem.canRead (leftBase + BitVec.ofNat 64 i) 1 = true
  rightRead : ∀ i < right.length, s.mem.canRead (rightBase + BitVec.ofNat 64 i) 1 = true

structure ScanBytes {initial : State} (keys : ScannedKeys initial) (s : State) (i : Nat) : Prop where
  leftBase : s.readReg64 (.gpr 12) = keys.leftBase
  rightBase : s.readReg64 (.gpr 20) = keys.rightBase
  leftLength : s.readReg64 (.gpr 11) = BitVec.ofNat 64 keys.left.length
  rightLength : s.readReg64 (.gpr 21) = BitVec.ofNat 64 keys.right.length
  index : s.readReg64 (.gpr 13) = BitVec.ofNat 64 i
  memory : s.mem = initial.mem

def keyExit : Ordering → Site
  | .lt => 36
  | .eq => 57
  | .gt => 41

def keyRetirement (s : State) (leftBase rightBase : Address) (left right : List UInt8)
    (i : Nat) : Nat → List Event
  | 0 => if left.length ≤ i then [23,24,34,35].map (marked s) else [23,24,25,26].map (marked s)
  | rest+1 =>
    let x := left[i]!
    let y := right[i]!
    ([23,24,25,26].map (marked s)) ++
      byteCompareEvents s.pc (leftBase + BitVec.ofNat 64 i) (rightBase + BitVec.ofNat 64 i) x.toBitVec y.toBitVec ++
      (if x = y then [marked s 32, marked s 33] ++ keyRetirement s leftBase rightBase left right (i+1) rest else [])

private theorem drop_compare {a b : List UInt8} {i : Nat}
    (left : i < a.length) (right : i < b.length) :
    keyScan (a.drop i) (b.drop i) =
      if a[i] < b[i] then .lt else if b[i] < a[i] then .gt else keyScan (a.drop (i + 1)) (b.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons left, List.drop_eq_getElem_cons right]
  rfl

/-- The two checked lengths select the exact native exits before indexing any
bytes. Equal bytes consume one position and re-enter the comparison loop.
A completed run leaves the same key bytes and all nonvolatile registers. -/
theorem key_loop {initial first : State} (entry : Entry initial)
    (keys : ScannedKeys first) (remaining : Nat) {s : State} {i : Nat}
    (ready : ScanBytes keys s i) (loaded : ImageLoaded initial.pc s.mem)
    (live : s.status = .Running) (pc : s.pc = sitePC initial.pc 23)
    (left : i ≤ keys.left.length) (right : i ≤ keys.right.length)
    (fuel : remaining = min keys.left.length keys.right.length - i) :
    ∃ t events, Replay initial.pc (continuation initial) s events t ∧
      t.pc = sitePC initial.pc (keyExit (keyScan (keys.left.drop i) (keys.right.drop i))) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      events = keyRetirement initial keys.leftBase keys.rightBase keys.left keys.right i remaining ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction remaining generalizing s i with
  | zero =>
    have either : i = keys.left.length ∨ i = keys.right.length := by omega
    have indexNat : keyCursor s = i := by
      unfold keyCursor
      rw [ready.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by have := keys.leftSmall; omega)]
    have leftNat : oldKeyLength s = keys.left.length := by
      unfold oldKeyLength
      rw [ready.leftLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show keys.left.length < 2^64 by have := keys.leftSmall; omega)]
    have rightNat : newKeyLength s = keys.right.length := by
      unfold newKeyLength
      rw [ready.rightLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show keys.right.length < 2^64 by have := keys.rightSmall; omega)]
    have run := key_bounds entry loaded live pc
    by_cases exhausted : i = keys.left.length
    · have headDone : oldKeyLength s ≤ keyCursor s := by rw [leftNat, indexNat]; omega
      rw [if_pos headDone] at run
      let u := (s.setPState (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr 13))
        (s.readReg64 (.gpr 11)))).setPC (sitePC initial.pc 34)
      have suffix := finished_key (s := u) entry loaded live rfl
      have leftNil : keys.left.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      by_cases rightEnd : i = keys.right.length
      · have rightNil : keys.right.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
        have lengths : u.readReg64 (.gpr 11) = u.readReg64 (.gpr 21) := by
          change s.readReg64 (.gpr 11) = s.readReg64 (.gpr 21)
          rw [ready.leftLength, ready.rightLength, ← exhausted, ← rightEnd]
        simp only [if_pos lengths] at suffix
        simp only [leftNil, rightNil, keyScan, keyExit]
        refine ⟨_, _, run.append suffix, rfl, live, rfl, rfl, ?_, fun _ _ _ => rfl⟩
        have ends : keys.left.length ≤ i := by omega
        simp only [keyRetirement, if_pos ends]
        rfl
      · have lengths : u.readReg64 (.gpr 11) ≠ u.readReg64 (.gpr 21) := by
          intro eq
          have same := congrArg BitVec.toNat eq
          change oldKeyLength s = newKeyLength s at same
          rw [leftNat, rightNat] at same
          omega
        simp only [if_neg lengths] at suffix
        rw [leftNil, List.drop_eq_getElem_cons (show i < keys.right.length by omega)]
        refine ⟨_, _, run.append suffix, rfl, live, rfl, rfl, ?_, fun _ _ _ => rfl⟩
        have ends : keys.left.length ≤ i := by omega
        simp only [keyRetirement, if_pos ends]
        rfl
    · have bound : i < keys.left.length := by omega
      have rightEnd : i = keys.right.length := either.resolve_left exhausted
      have readOther : ¬ oldKeyLength s ≤ keyCursor s := by rw [leftNat, indexNat]; omega
      have endRight : newKeyLength s ≤ keyCursor s := by rw [rightNat, indexNat]; omega
      rw [if_neg readOther, if_pos endRight] at run
      rw [List.drop_eq_getElem_cons bound, List.drop_eq_nil_iff.mpr (by omega : keys.right.length ≤ i)]
      refine ⟨_, _, run, rfl, live, rfl, rfl, ?_, fun _ _ _ => rfl⟩
      have continues : ¬ keys.left.length ≤ i := by omega
      simp only [keyRetirement, if_neg continues]
  | succ n ih =>
    have leftHit : i < keys.left.length := by omega
    have rightHit : i < keys.right.length := by omega
    have indexNat : keyCursor s = i := by
      unfold keyCursor
      rw [ready.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by have := keys.leftSmall; omega)]
    have leftNat : oldKeyLength s = keys.left.length := by
      unfold oldKeyLength
      rw [ready.leftLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show keys.left.length < 2^64 by have := keys.leftSmall; omega)]
    have rightNat : newKeyLength s = keys.right.length := by
      unfold newKeyLength
      rw [ready.rightLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show keys.right.length < 2^64 by have := keys.rightSmall; omega)]
    have leftWithin : ¬ oldKeyLength s ≤ keyCursor s := by rw [leftNat, indexNat]; omega
    have rightWithin : ¬ newKeyLength s ≤ keyCursor s := by rw [rightNat, indexNat]; omega
    let u := (s.setPState (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr 13))
      (s.readReg64 (.gpr 21)))).setPC (sitePC initial.pc 27)
    have bounds := key_bounds entry loaded live pc
    rw [if_neg leftWithin, if_neg rightWithin] at bounds
    have leftAddr : byteLeft u = keys.leftBase + BitVec.ofNat 64 i := by
      change s.readReg64 (.gpr 12) + s.readReg64 (.gpr 13) = _
      rw [ready.leftBase, ready.index]
    have rightAddr : byteRight u = keys.rightBase + BitVec.ofNat 64 i := by
      change s.readReg64 (.gpr 20) + s.readReg64 (.gpr 13) = _
      rw [ready.rightBase, ready.index]
    have mem : u.mem = first.mem := ready.memory
    have leftGrant : u.mem.canRead (byteLeft u) 1 = true := by
      rw [mem, leftAddr]; exact keys.leftRead i leftHit
    have rightGrant : u.mem.canRead (byteRight u) 1 = true := by
      rw [mem, rightAddr]; exact keys.rightRead i rightHit
    have compared := compare_bytes (s := u) entry loaded live rfl leftGrant rightGrant
    let a := u.mem.read8 (byteLeft u)
    let b := u.mem.read8 (byteRight u)
    let v := loadFinished (loadFinished u 14 (byteLeft u)) 15 (byteRight u)
    let w := (v.setPState (flags32 (a.zeroExtend 32) (b.zeroExtend 32))).setPC
      (sitePC initial.pc (byteCompareTarget a b))
    have aVal : a = keys.left[i].toBitVec := by
      change u.mem.read8 (byteLeft u) = _
      rw [mem, leftAddr]; exact keys.leftByte i leftHit
    have bVal : b = keys.right[i].toBitVec := by
      change u.mem.read8 (byteRight u) = _
      rw [mem, rightAddr]; exact keys.rightByte i rightHit
    have hlt : a < b ↔ keys.left[i] < keys.right[i] := by rw [aVal, bVal]; exact UInt8.lt_iff_toBitVec_lt.symm
    have hgt : b < a ↔ keys.right[i] < keys.left[i] := by rw [aVal, bVal]; exact UInt8.lt_iff_toBitVec_lt.symm
    have step := bounds.append compared
    have kept : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → w.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      intro r lo hi
      have n14 : r ≠ 14#5 := by intro eq; subst r; contradiction
      have n15 : r ≠ 15#5 := by intro eq; subst r; contradiction
      have n31 : r ≠ 31#5 := by intro eq; subst r; contradiction
      simp [w, v, loadFinished, u, State.advancePC, State.setPC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, n14, n15, n31]
    rw [drop_compare leftHit rightHit]
    by_cases lt : a < b
    · rw [if_pos (hlt.mp lt)]
      have atLower : w.pc = sitePC initial.pc (keyExit .lt) := by
        simp [w, byteCompareTarget, lt, keyExit, State.setPC]
      refine ⟨w, _, step, atLower, live, rfl, rfl, ?_, kept⟩
      have distinct : keys.left[i]! ≠ keys.right[i]! := by
        rw [getElem!_pos keys.left i leftHit, getElem!_pos keys.right i rightHit]
        exact fun same => UInt8.lt_irrefl _ (same ▸ hlt.mp lt)
      simp only [keyRetirement, if_neg distinct, List.append_nil, leftAddr, rightAddr]
      rw [getElem!_pos keys.left i leftHit, getElem!_pos keys.right i rightHit, ← aVal, ← bVal]
      simp only [a, b, leftAddr, rightAddr]
    · rw [if_neg (fun less => lt (hlt.mpr less))]
      by_cases gt : b < a
      · rw [if_pos (hgt.mp gt)]
        have atGreater : w.pc = sitePC initial.pc (keyExit .gt) := by
          simp [w, byteCompareTarget, lt, gt, keyExit, State.setPC]
        refine ⟨w, _, step, atGreater, live, rfl, rfl, ?_, kept⟩
        have distinct : keys.left[i]! ≠ keys.right[i]! := by
          rw [getElem!_pos keys.left i leftHit, getElem!_pos keys.right i rightHit]
          exact fun same => UInt8.lt_irrefl _ (same.symm ▸ hgt.mp gt)
        simp only [keyRetirement, if_neg distinct, List.append_nil, leftAddr, rightAddr]
        rw [getElem!_pos keys.left i leftHit, getElem!_pos keys.right i rightHit, ← aVal, ← bVal]
        simp only [a, b, leftAddr, rightAddr]
      · rw [if_neg (fun more => gt (hgt.mpr more))]
        have repeatPC : w.pc = sitePC initial.pc 32 := by
          simp [w, byteCompareTarget, lt, gt, State.setPC]
        let next := writeAt w 13 (w.readReg64 (.gpr 13) + 1) (sitePC initial.pc 23)
        have bump := next_key_byte (s := w) entry loaded live repeatPC
        have nextState : ScanBytes keys next (i + 1) := by
          refine ⟨ready.leftBase, ready.rightBase, ready.leftLength,
            ready.rightLength, ?_, ready.memory⟩
          change s.readReg64 (.gpr 13) + 1 = _
          rw [ready.index, BitVec.ofNat_add]
          rfl
        obtain ⟨t, trace, finalRun, found, tLive, memSame, spSame, traceEq, rest⟩ :=
          ih nextState loaded live rfl (by omega) (by omega) (by omega)
        refine ⟨t, _, step.append (bump.append finalRun), found, tLive, memSame, spSame, ?_, ?_⟩
        · have equalBytes : keys.left[i]! = keys.right[i]! := by
            rw [getElem!_pos keys.left i leftHit, getElem!_pos keys.right i rightHit]
            apply UInt8.toNat_inj.mp
            have noLT : ¬ keys.left[i] < keys.right[i] := fun h => lt (hlt.mpr h)
            have noGT : ¬ keys.right[i] < keys.left[i] := fun h => gt (hgt.mpr h)
            exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => noGT (UInt8.lt_iff_toNat_lt.mpr h)))
              (Nat.le_of_not_gt (fun h => noLT (UInt8.lt_iff_toNat_lt.mpr h)))
          simp only [traceEq, keyRetirement, if_pos equalBytes, leftAddr, rightAddr, List.append_assoc]
          rw [getElem!_pos keys.left i leftHit, getElem!_pos keys.right i rightHit, ← aVal, ← bVal]
          simp only [a, b, leftAddr, rightAddr]
        · intro r lo hi
          have ne : r ≠ 13#5 := by intro eq; subst r; contradiction
          exact (rest r lo hi).trans ((Discv5.Model.MsgField.ARM64.write_other _ _ _ _ _ ne).trans (kept r lo hi))

end Discv5.EntrySet.ARM64
