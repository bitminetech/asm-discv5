import Proofs.Discv5EntrySetARM64Readback

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

def scanTarget (same : Bool) (index total : Nat) : Site :=
  if same then 57 else if index = total then 38 else 41

def tableRetirement (s : State) (key : List UInt8) (index : Nat) : List (List UInt8) → List Event
  | [] => [marked s 14, marked s 15]
  | old :: rest =>
    let address := slotAddress s index
    [marked s 14, marked s 15] ++ ([16,17,18,19].map (marked s)) ++
      [.caller ⟨sitePC s.pc 20, some (address, 1), none⟩, marked s 21, marked s 22] ++
      keyRetirement s (address + BitVec.ofNat 64 keyOffset) (keyLoan s).base
        old key 0 (min old.length key.length) ++
      (if keyScan old key = .lt then [marked s 36, marked s 37] ++ tableRetirement s key (index+1) rest else [])

structure TableScan (initial s : State) (i : Nat) : Prop where
  here : s.pc = sitePC initial.pc 14
  live : s.status = .Running
  frame : DataFrame initial s.mem
  stable : StableTable initial s
  state : s.readReg64 (.gpr 19) = stateAddress initial
  keyBase : s.readReg64 (.gpr 20) = (keyLoan initial).base
  keySize : s.readReg64 (.gpr 21) = BitVec.ofNat 64 (keyLength initial)
  index : s.readReg64 (.gpr 24) = BitVec.ofNat 64 i
  count : s.readReg64 (.gpr 25) = BitVec.ofNat 64 (count initial)

theorem table_scan {initial : State} (entry : Entry initial) (remaining : Nat)
    {s : State} {i : Nat} (ready : TableScan initial s i) (start : i ≤ count initial)
    (fuel : remaining = count initial - i) :
    let suffix := (oldEntries initial).drop i
    let (delta, same) := scan (input initial).key suffix
    ∃ t events, Replay initial.pc (continuation initial) s events t ∧
      t.pc = sitePC initial.pc (scanTarget same (i + delta) (count initial)) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 24) = BitVec.ofNat 64 (i + delta) ∧
      events = tableRetirement initial (input initial).key i (suffix.map Discv5.EntrySet.Entry.key) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 25 → r ≠ 24#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have nSmall := entry.countBound
  change count initial ≤ 16 at nSmall
  have ni : scanIndex s = i := by
    unfold scanIndex
    rw [ready.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have nc : scanCount s = count initial := by
    unfold scanCount
    rw [ready.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have overallLength : (oldEntries initial).length = count initial := entries_count _ _ _
  induction remaining generalizing s i with
  | zero =>
    have equal : i = count initial := by omega
    have suffixNil : (oldEntries initial).drop i = [] :=
      List.drop_eq_nil_iff.mpr (by omega)
    have leading := scan_bounds entry (ready.frame.caller_image entry) ready.live ready.here
    have done : scanCount s ≤ scanIndex s := by rw [ni, nc, equal]; exact Nat.le_refl _
    rw [if_pos done] at leading
    simp only [suffixNil, scan, Nat.add_zero, scanTarget, Bool.false_eq_true, if_false, if_pos equal]
    exact ⟨_, _, leading, rfl, ready.live, rfl, rfl, ready.index, rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have bound : i < count initial := by omega
    have oldList : i < (oldEntries initial).length := by omega
    have less : ¬ scanCount s ≤ scanIndex s := by rw [ni, nc]; omega
    let begin := (s.setPState (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr 24))
      (s.readReg64 (.gpr 25)))).setPC (sitePC initial.pc 16)
    have test := scan_bounds entry (ready.frame.caller_image entry) ready.live ready.here
    rw [if_neg less] at test
    have fit : i < capacity := Nat.lt_of_lt_of_le bound entry.countBound
    have position : slotPointer begin = (slotRegion initial i 0 1).base := by
      unfold slotPointer
      change s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 24) * 96 = _
      rw [ready.state, ready.index, slot_region_base, BitVec.add_zero]
      change stateAddress initial + 504#64 + BitVec.ofNat 64 i * 96#64 =
        stateAddress initial + 504#64 + BitVec.ofNat 64 (96 * i)
      rw [BitVec.ofNat_mul, BitVec.mul_comm]
    have readTag : begin.mem.canRead (slotPointer begin) 1 = true := by
      rw [position]
      exact read_piece _ _ (slot_fits (s := initial) fit (off := 0) (width := 1) (by decide))
        (ready.frame.reads (table initial) (by simp [readRegions]))
    let u := reachKey initial.pc begin
    have enter := reach_key (s := begin) entry (ready.frame.caller_image entry) ready.live rfl readTag
    obtain ⟨keys, left, right, lbase, rbase⟩ := key_scanned entry ready.stable ready.frame bound
    have atSlot : (oldEntries initial)[i] = readSlot initial initial.mem i :=
      entries_at initial initial.mem (count initial) i bound
    have lenKey : keys.right.length = keyLength initial := by rw [right]; exact readBytes_length _ _ _
    have lenSlot : keys.left.length = (oldByte initial initial.mem i 0).toNat := by
      rw [left]; exact readBytes_length _ _ _
    have tagSame : s.mem.read8 (slotAddress initial i) = initial.mem.read8 (slotAddress initial i) := by
      apply read_byte_eq
      apply ready.stable.tableCells
      apply slot_subset entry fit (off := 0) (width := 1) (by decide)
      refine ⟨0, by decide, ?_⟩
      rw [slot_region_base, BitVec.add_zero, BitVec.add_zero]
    have nativePos : slotPointer begin = slotAddress initial i := by
      rw [position, slot_region_base, BitVec.add_zero]
    have scanStart : ScanBytes keys u 0 := by
      refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
      · change slotPointer begin + 8#64 = _
        rw [nativePos, lbase]
        rfl
      · change s.readReg64 (.gpr 20) = _
        rw [ready.keyBase, rbase]
      · change (s.mem.read8 (slotPointer begin)).zeroExtend 64 = _
        rw [nativePos, tagSame, lenSlot]
        change (initial.mem.read8 (slotAddress initial i)).zeroExtend 64 =
          BitVec.ofNat 64 (oldByte initial initial.mem i 0).toNat
        simp [oldByte, BitVec.zeroExtend, BitVec.add_zero]
      · change s.readReg64 (.gpr 21) = _
        rw [ready.keySize, lenKey]
    obtain ⟨v, kt, compared, cmpPC, cmpLive, cmpMem, cmpSP, keyTrace, cmpRegs⟩ :=
      key_loop entry keys (min keys.left.length keys.right.length) scanStart
        (ready.frame.caller_image entry) ready.live rfl (by omega) (by omega) (by omega)
    simp only [List.drop_zero, left, right] at cmpPC
    have path := test.append (enter.append compared)
    rw [lbase, rbase, left, right] at keyTrace
    have normalTrace := congrArg (fun xs : List Event => [marked initial 14, marked initial 15] ++
      ([16,17,18,19].map (marked initial)) ++
      [.caller ⟨sitePC initial.pc 20, some (slotPointer begin, 1), none⟩, marked initial 21, marked initial 22] ++ xs) keyTrace
    rw [nativePos] at normalTrace
    have surviving (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 25) :
        v.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have n9 : r ≠ 9#5 := by intro eq; subst r; contradiction
      have n10 : r ≠ 10#5 := by intro eq; subst r; contradiction
      have n11 : r ≠ 11#5 := by intro eq; subst r; contradiction
      have n12 : r ≠ 12#5 := by intro eq; subst r; contradiction
      have n13 : r ≠ 13#5 := by intro eq; subst r; contradiction
      have n31 : r ≠ 31#5 := by intro eq; subst r; contradiction
      rw [cmpRegs r lo (by omega)]
      simp [u, reachKey, writeAt, begin, State.setPState, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, n9, n10, n11, n12, n13, n31]
    rw [List.drop_eq_getElem_cons oldList, atSlot]
    cases comparedKey : keyScan (readSlot initial initial.mem i).key (input initial).key with
    | eq =>
      rw [comparedKey] at cmpPC
      simp only [scan, comparedKey, Nat.add_zero, scanTarget, if_true]
      refine ⟨v, _, path, cmpPC, cmpLive, cmpMem, cmpSP, (surviving 24 (by decide) (by decide)).trans ready.index,
        ?_, fun r lo hi _ => surviving r lo hi⟩
      simp only [List.map_cons, tableRetirement, comparedKey, reduceCtorEq, if_false, List.append_nil]
      simpa only [List.append_assoc, nativePos] using normalTrace
    | gt =>
      rw [comparedKey] at cmpPC
      simp only [scan, comparedKey, Nat.add_zero, scanTarget, Bool.false_eq_true, if_false,
        if_neg (show i ≠ count initial by omega)]
      refine ⟨v, _, path, cmpPC, cmpLive, cmpMem, cmpSP, (surviving 24 (by decide) (by decide)).trans ready.index,
        ?_, fun r lo hi _ => surviving r lo hi⟩
      simp only [List.map_cons, tableRetirement, comparedKey, reduceCtorEq, if_false, List.append_nil]
      simpa only [List.append_assoc, nativePos] using normalTrace
    | lt =>
      rw [comparedKey] at cmpPC
      have frame : DataFrame initial v.mem := cmpMem.symm ▸ ready.frame
      let w := writeAt v 24 (v.readReg64 (.gpr 24) + 1) (sitePC initial.pc 14)
      have next := next_slot (s := v) entry (frame.caller_image entry) cmpLive cmpPC
      have current : w.readReg64 (.gpr 24) = BitVec.ofNat 64 (i + 1) := by
        unfold w
        rw [write_same _ _ _ _ (by decide), surviving 24 (by decide) (by decide), ready.index, BitVec.ofNat_add]
        rfl
      have other (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 25) (diff : r ≠ 24#5) :
          w.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
        (write_other _ _ _ _ _ diff).trans (surviving r lo hi)
      have table : StableTable initial w :=
        ⟨fun a owns => (congrArg (·.cells a) cmpMem).trans (ready.stable.tableCells a owns),
          fun a owns => (congrArg (·.cells a) cmpMem).trans (ready.stable.keyCells a owns)⟩
      have nextReady : TableScan initial w (i + 1) :=
        ⟨rfl, cmpLive, frame, table, (other 19 (by decide) (by decide) (by decide)).trans ready.state,
          (other 20 (by decide) (by decide) (by decide)).trans ready.keyBase,
          (other 21 (by decide) (by decide) (by decide)).trans ready.keySize,
          current, (other 25 (by decide) (by decide) (by decide)).trans ready.count⟩
      have nextIndex : scanIndex w = i + 1 := by
        unfold scanIndex
        rw [current, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have nextCount : scanCount w = count initial := by
        unfold scanCount
        rw [nextReady.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨t, trace, suffix, tPC, tLive, tMem, tSP, tIndex, remainingTrace, keep⟩ :=
        ih nextReady (by omega) (by omega) nextIndex nextCount
      simp only [scan, comparedKey]
      have add : i + ((scan (input initial).key ((oldEntries initial).drop (i + 1))).1 + 1) =
          i + 1 + (scan (input initial).key ((oldEntries initial).drop (i + 1))).1 := by omega
      rw [add]
      refine ⟨t, _, path.append (next.append suffix), tPC, tLive, tMem.trans cmpMem, tSP.trans cmpSP, tIndex,
        ?_, fun r lo hi diff => (keep r lo hi diff).trans (other r lo hi diff)⟩
      simp only [List.map_cons, tableRetirement, comparedKey, if_true, remainingTrace, List.append_assoc, nativePos, keyTrace]

end Discv5.EntrySet.ARM64
