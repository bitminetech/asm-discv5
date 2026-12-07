import Proofs.Discv5OwnedKeyRISCV64Data
import Proofs.Discv5OwnedKeyRISCV64Call

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def sameLength (s : Machine) (i : Candidate) : Bool := keyLength s == BitVec.ofNat 64 (count i)
def hit (p : Placement) (s : Machine) (i : Candidate) : Bool :=
  matchesKey (keyByte p s) (keyLength s).toNat (tableKey i)

theorem hit_check (p : Placement) (s : Machine) (i : Candidate) :
    hit p s i = (sameLength s i &&
      (Discv5.Reference.byteEqual (keyByte p s) (fun k => (tableKey i)[k]!) (count i) == 1)) := by
  unfold hit sameLength
  rw [matches_table]
  suffices len : (count i == (keyLength s).toNat) = (keyLength s == BitVec.ofNat 64 (count i)) by rw [len]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun eq => BitVec.eq_of_toNat_eq (eq.symm.trans (count_nat i).symm),
    fun eq => (count_nat i).symm.trans (congrArg BitVec.toNat eq).symm⟩

def argumentTrace (base : Address) (i : Candidate) : List Access :=
  [event base 21 (rowAddress base i.val + 0#64), event base 22, event base 23, event base 24,
    event base 25, event base 26]

def probeTrace (s : Machine) (base : Address) (i : Candidate) : List Access :=
  [event base 19 (rowAddress base i.val + 1#64), event base 20] ++
    if sameLength s i then
      argumentTrace base i ++ [event base callSite] ++
      compareEvents base (key s) (nameAddress base i) (count i) ++ [event base resumeSite]
    else []

private theorem arguments {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (i : Candidate) {remaining : Nat}
    (ready : LoopState p initial base 21 s i.val remaining) :
    ∃ t, BodyReplay base (link initial) s (argumentTrace base i) t ∧
      LoopState p initial base callSite t i.val remaining ∧
      t.regs.get? .x10 = some (key initial) ∧ t.regs.get? .x11 = some (nameAddress base i) ∧
      t.regs.get? .x12 = some (keyLength initial) := by
  obtain ⟨h21, c22⟩ := metadataAt (j := 22) entry ready.cursor i (off := 0) (by decide) ready.row rfl rfl rfl
  obtain ⟨h22, c23⟩ := c22.auipcAt (j := 23) entry .x11 (-3) rfl rfl
  obtain ⟨h23, c24⟩ := c23.addAt (j := 24) entry .x11 .x11 (base + 54 + (-12288#64)) (-1574)
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]; rfl) rfl rfl
  have name : base + 54 + (-12288#64) + (BitVec.ofInt 12 (-1574)).signExtend 64 = (names base).base := by
    change base + 54#64 + (-12288#64) + (-1574#64) = base + (-13808#64)
    simp only [BitVec.add_assoc]
    rfl
  obtain ⟨h24, c25⟩ := c24.sumAt (j := 25) entry .x11 .x11 .x5 (names base).base (BitVec.ofNat 64 (start i))
    (by
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
      exact congrArg some name)
    (by
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
      rw [(Frame.refl p initial).lengthByte entry i 0 (by decide), Nat.add_zero, start_word]) rfl rfl
  obtain ⟨h25, c26⟩ := c25.sumAt (j := 26) entry .x10 .zero .x9 0 (key initial) rfl
    (by simpa (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using ready.key) rfl rfl
  obtain ⟨h26, c27⟩ := c26.sumAt (j := 27) entry .x12 .zero .x18 0 (keyLength initial) rfl
    (by simpa (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using ready.length) rfl rfl
  exact ⟨_, h21.append (h22.append (h23.append (h24.append (h25.append h26)))),
    ⟨c27,
      by simpa (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other] using ready.key,
      by simpa (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other] using ready.length,
      by simpa (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other] using ready.row,
      by simpa (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other] using ready.count⟩,
    by
      simp (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other, read_put]
      exact congrArg some (BitVec.zero_add _),
    by simp (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other, read_put, nameAddress],
    by
      simp (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other, read_put]
      exact congrArg some (BitVec.zero_add _)⟩

private theorem branch_value (a b : Nat → BitVec 8) (n : Nat) :
    ((Discv5.Reference.byteEqual a b n == 0#64) == false) = (Discv5.Reference.byteEqual a b n == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

private theorem compare_yes {a b : Nat → BitVec 8} {n : Nat}
    (h : (Discv5.Reference.byteEqual a b n == 1#64) = true) :
    Discv5.Reference.byteEqual a b n = 1#64 := beq_iff_eq.mp h

theorem probe {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (i : Candidate) {remaining : Nat}
    (ready : LoopState p initial base 19 s i.val remaining) :
    ∃ t, Replay base (link initial) s (probeTrace initial base i) t ∧
      (if hit p initial i then Cursor p initial base 33 t ∧ t.regs.get? .x10 = some 1
       else LoopState p initial base 29 t i.val remaining) := by
  obtain ⟨load, c20⟩ := metadataAt (j := 20) entry ready.cursor i (off := 1) (by decide) ready.row rfl rfl rfl
  let u := writeAdvance base 19 s .x5 (((view p initial).byteAt (rowAddress base i.val + 1#64)).zeroExtend 64)
    (sitePC base 20)
  have at20 : Cursor p initial base 20 u := c20
  have len : Gpr.read (prepared base 20 u) .x5 = some (BitVec.ofNat 64 (count i)) := by
    simp (config := {decide := true}) only [u, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
    rw [(Frame.refl p initial).lengthByte entry i 1 (by decide), count_word]
  have keyLen : Gpr.read (prepared base 20 u) .x18 = some (keyLength initial) := by
    simpa (config := {decide := true}) only [u, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using ready.length
  have still (j : Fin 48) (c : Cursor p initial base j (jumpTo u (sitePC base j))) :
      LoopState p initial base j (jumpTo u (sitePC base j)) i.val remaining := by
    exact ⟨c,
      by simpa (config := {decide := true}) only [u, jumpTo, writeAdvance, prepared, Gpr.write, read_put_other] using ready.key,
      by simpa (config := {decide := true}) only [u, jumpTo, writeAdvance, prepared, Gpr.write, read_put_other] using ready.length,
      by simpa (config := {decide := true}) only [u, jumpTo, writeAdvance, prepared, Gpr.write, read_put_other] using ready.row,
      by simpa (config := {decide := true}) only [u, jumpTo, writeAdvance, prepared, Gpr.write, read_put_other] using ready.count⟩
  cases lengths : sameLength initial i with
  | false =>
    obtain ⟨skip, c29⟩ := at20.branchAt (j := 29) entry .x5 .x18 (BitVec.ofNat 64 (count i)) (keyLength initial)
      false true 28 len keyLen rfl (by rw [(BEq.comm : (BitVec.ofNat 64 (count i) == keyLength initial) = (keyLength initial == BitVec.ofNat 64 (count i)))]; change (sameLength initial i == false) = true; rw [lengths]; rfl) rfl
    have no : hit p initial i = false := by simp [hit_check, lengths]
    exact ⟨_, by simpa only [probeTrace, lengths, Bool.false_eq_true, if_false, List.append_nil]
      using (load.append skip).raw, by simpa only [no, Bool.false_eq_true, if_false] using still 29 c29⟩
  | true =>
    obtain ⟨fall, c21⟩ := at20.branchAt (j := 21) entry .x5 .x18 (BitVec.ofNat 64 (count i)) (keyLength initial)
      false false 28 len keyLen rfl (by rw [(BEq.comm : (BitVec.ofNat 64 (count i) == keyLength initial) = (keyLength initial == BitVec.ofNat 64 (count i)))]; change (sameLength initial i == false) = false; rw [lengths]; rfl) rfl
    have matchSize : keyLength initial = BitVec.ofNat 64 (count i) := beq_iff_eq.mp lengths
    obtain ⟨before, args, readyCall, lhs, rhs, size⟩ := arguments entry i (still 21 c21)
    obtain ⟨after, called, ret, rval, held⟩ := invoke_compare callee entry readyCall.cursor i matchSize lhs rhs
      (size.trans (congrArg some matchSize))
    let result := Discv5.Reference.byteEqual (keyByte p initial) (fun k => (tableKey i)[k]!) (count i)
    have readyResult : Gpr.read (prepared base resumeSite after) .x10 = some result :=
      (read_put_other _ _ _ _ (by decide)).trans rval
    have tests : ((result == 0#64) == false) = hit p initial i := by
      rw [hit_check, lengths, Bool.true_and]
      exact branch_value (keyByte p initial) (fun k => (tableKey i)[k]!) (count i)
    cases accepted : hit p initial i with
    | false =>
      obtain ⟨branch, c29⟩ := ret.branchAt (j := 29) entry .x10 .zero result 0 false false 12 readyResult
        rfl rfl (tests.trans accepted) rfl
      refine ⟨jumpTo after (sitePC base 29), ?_, ?_⟩
      · have path := (load.append (fall.append args)).raw.append (called.append branch.raw)
        simpa only [probeTrace, lengths, if_true, List.append_assoc, List.cons_append, List.nil_append] using path
      · simp only [accepted, Bool.false_eq_true, if_false]
        exact ⟨c29,
          (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using (held .x9 rfl (by decide)).trans readyCall.key),
          (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using (held .x18 rfl (by decide)).trans readyCall.length),
          (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using (held .x19 rfl (by decide)).trans readyCall.row),
          (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using (held .x20 rfl (by decide)).trans readyCall.count)⟩
    | true =>
      obtain ⟨branch, c33⟩ := ret.branchAt (j := 33) entry .x10 .zero result 0 false true 12 readyResult
        rfl rfl (tests.trans accepted) rfl
      refine ⟨jumpTo after (sitePC base 33), ?_, ?_⟩
      · have path := (load.append (fall.append args)).raw.append (called.append branch.raw)
        simpa only [probeTrace, lengths, if_true, List.append_assoc, List.cons_append, List.nil_append] using path
      · simp only [accepted, if_true]
        refine ⟨c33, ?_⟩
        have isOne : result = 1#64 := by
          apply compare_yes
          have h := hit_check p initial i
          rw [accepted, lengths, Bool.true_and] at h
          exact h.symm
        simp (config := {decide := true}) only [jumpTo, read_put_other]
        exact rval.trans (congrArg some isOne)

end Discv5.OwnedKey.RISCV64
