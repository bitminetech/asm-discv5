import Proofs.Discv5EmitDoneARM64Reserve

namespace Discv5.EmitDone.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (write_permission sitePC)
open Discv5.Bucket.ARM64 (offset_in wordBytes write64_bytes)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 5000
set_option maxHeartbeats 650000

theorem copy_boundary {actual : Nat} {s v : State} (entry : Entry actual s)
    (boundary : Boundary s v.mem) (fits : Fits s) (result : v.readReg64 .x0 = (actionBytes s).base) :
    Boundary s (foundStore v).mem := by
  have memory : (foundStore v).mem = v.mem.writeBytes ((actionBytes s).base + 48#64) (wordBytes (v.readReg64 (.gpr 20))) := by
    change v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20)) = _
    rw [result, write64_bytes]
  rw [memory]
  refine boundary.write _ _ ?_
  intro i hi
  change i < 8 at hi
  apply action_inside_loan entry fits
  rw [BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
  exact offset_in (action_extent_valid entry fits) (by change 48 + i < 56; omega)

theorem payload_dest {s v : State} (result : v.readReg64 .x0 = (actionBytes s).base) :
    Discv5.Copy.ARM64.destination (copyEntryState s v) = (actionBytes s).base + 16#64 := by
  change v.readReg64 .x0 + 16#64 = _
  rw [result]

theorem call_copy_entry {actual : Nat} {s v : State} (entry : Entry actual s)
    (boundary : Boundary s (foundStore v).mem) (fits : Fits s)
    (result : v.readReg64 .x0 = (actionBytes s).base) (source : v.readReg64 (.gpr 19) = (input s).base)
    (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    Discv5.Copy.ARM64.Entry (copyEntryState s v) := by
  let u := copyEntryState s v
  have dst := payload_dest result
  have src : Discv5.Copy.ARM64.source u = (input s).base := source
  have size : Discv5.Copy.ARM64.size u = 32 := rfl
  have ret : Discv5.Copy.ARM64.continuation u = copyResume s.pc := rfl
  have low := entry.codeBelow
  have copyNat : (copyPC s.pc).toNat = s.pc.toNat - 10640 :=
    BitVec.toNat_sub_of_le (show 10640 ≤ s.pc.toNat from low)
  have resumeIn : (callerCode s).Contains (copyResume s.pc) :=
    offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by decide : 76 < 104)
  have separate : ¬Within (copyPC s.pc) 48 (copyResume s.pc) := by
    intro geom
    obtain ⟨i, fit, atI⟩ := geom
    have inside := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) fit
    change (copyCode s).Contains (copyPC s.pc + BitVec.ofNat 64 i) at inside
    rw [← atI] at inside
    change (copyPC s.pc).toNat ≤ (copyResume s.pc).toNat ∧
      (copyResume s.pc).toNat < (copyPC s.pc).toNat + 48 at inside
    change s.pc.toNat ≤ (copyResume s.pc).toNat ∧
      (copyResume s.pc).toNat < s.pc.toNat + 104 at resumeIn
    omega
  have dstLoan {a : Address} (inDst : Within (Discv5.Copy.ARM64.destination u) (Discv5.Copy.ARM64.size u) a) :
      (Discv5.Action.ARM64.loan s).Contains a := by
    rw [dst, size] at inDst
    obtain ⟨i, fitsI, rfl⟩ := inDst
    apply action_inside_loan entry fits
    rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact offset_in (action_extent_valid entry fits) (by change 16 + i < 56; omega)
  refine {
    cursor := { live := ⟨boundary.copyImage entry, live, separate⟩
                count := rfl
                writable := ?_
                readable := ?_
                codeSeparate := ?_
                buffersSeparate := ?_ }
    codeValid := entry.codeValid (copyCode s) (by simp [imageRegions])
    sourceValid := ?_
    outputValid := ?_
    stackAligned := ?_
    returnAligned := (entry.callerImage (19 : Site)).1
    returnExecutable := ?_
  }
  · change (foundStore v).mem.canWrite (Discv5.Copy.ARM64.destination u) (Discv5.Copy.ARM64.size u) = true
    rw [dst, size]
    exact payload_writable entry boundary fits 16 32 (by decide)
  · change (foundStore v).mem.canRead (Discv5.Copy.ARM64.source u) (Discv5.Copy.ARM64.size u) = true
    rw [src, size]
    rw [Discv5.ENREndpoint.ARM64.canRead_same (input s).base 32 (fun i hi =>
      boundary.inputCells entry (offset_in entry.inputValid (show i < (input s).size from hi)))]
    exact entry.inputRead
  · intro a h d
    obtain ⟨i, fit, rfl⟩ := h
    have inside := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) fit
    exact entry.bufferApart (copyCode s) (by simp [readRegions, imageRegions]) _ inside (dstLoan d)
  · intro a h d
    change Within (Discv5.Copy.ARM64.source u) (Discv5.Copy.ARM64.size u) a at h
    rw [src, size] at h
    obtain ⟨i, fit, rfl⟩ := h
    exact entry.bufferApart (input s) (by simp [readRegions]) _ (offset_in entry.inputValid fit) (dstLoan d)
  · rw [src, size]
    exact entry.inputValid
  · rw [dst, size]
    have valid := action_extent_valid entry fits
    change (actionBytes s).base.toNat + 56 ≤ 2^64 at valid
    change ((actionBytes s).base + 16#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_add_of_lt (show (actionBytes s).base.toNat + 16 < 2^64 by omega)]
    change (actionBytes s).base.toNat + 16 + 32 ≤ 2^64
    omega
  · change v.sp.toNat % 16 = 0
    rw [sp]
    exact stack_aligned entry
  · rw [ret]
    exact (boundary.callerImage entry (19 : Site)).2.1

abbrev CheckedCopy := Equal Discv5.Copy.ARM64.requirements

theorem invoke_copy {actual : Nat} {s v : State} (checked : CheckedCopy) (entry : Entry actual s)
    (boundary : Boundary s (foundStore v).mem) (fits : Fits s)
    (result : v.readReg64 .x0 = (actionBytes s).base) (source : v.readReg64 (.gpr 19) = (input s).base)
    (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    ∃ t trace, Discv5.Copy.ARM64.Completed (copyEntryState s v) t trace ∧ trace.length = 28 ∧
      t.pc = copyResume s.pc ∧ t.sp = (stack s).base ∧
      Discv5.Copy.ARM64.readBytes t.mem ((actionBytes s).base + 16#64) 32 =
        Discv5.Copy.ARM64.readBytes (foundStore v).mem (input s).base 32 ∧
      (∀ a, ¬Within ((actionBytes s).base + 16#64) 32 a → t.mem.cells a = (foundStore v).mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a := by
  let u := copyEntryState s v
  have valid := call_copy_entry entry boundary fits result source live sp
  obtain ⟨t, trace, replay, _, count, _⟩ := checked.termination u valid
  obtain ⟨pc, kept⟩ := checked.abi u t trace valid replay
  obtain ⟨_, bytes⟩ := checked.reference u t trace valid replay
  obtain ⟨_, frame, perms⟩ := checked.memorySafety u t trace valid replay
  have size : Discv5.Copy.ARM64.size u = 32 := rfl
  have src : Discv5.Copy.ARM64.source u = (input s).base := source
  have dst := payload_dest result
  rw [size] at count
  rw [size, src, dst] at bytes
  rw [size, dst] at frame
  have lastSP : t.sp = (stack s).base :=
    (show (Discv5.Copy.ARM64.kept t).sp = (Discv5.Copy.ARM64.kept u).sp from congrArg State.sp kept).trans sp
  exact ⟨t, trace, replay, count, pc, lastSP, bytes, frame, fun a => (perms a).trans (boundary.perms a)⟩

end Discv5.EmitDone.ARM64
