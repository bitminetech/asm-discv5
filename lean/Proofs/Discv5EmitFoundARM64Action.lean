import Proofs.Discv5EmitFoundARM64Prepare
import Requirements.Discv5ActionARM64

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (offset_in read32_agrees savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm)


set_option maxRecDepth 5000
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem action_memory (s : State) :
    (actionEntryState s).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := by
  simp only [actionEntryState, beforeAction, alignedLength, adjustLength, lengthLoaded, pointerLoaded, offsetLoaded, stateSaved,
    Discv5.Model.NodeCount.ARM64.writeAt, Discv5.Bucket.ARM64.pushed, State.writeReg64, State.setPC, State.setMem,
    stack, Discv5.Bucket.ARM64.stack]

theorem action_cells {actual : Nat} {s : State} (entry : Entry actual s)
    {a : Address} (apart : ¬ (stack s).Contains a) :
    (actionEntryState s).mem.cells a = s.mem.cells a := by
  rw [action_memory]
  exact stack_prefix_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) apart

theorem action_permission (s : State) (test : Option Perm → Bool) (a : Address) (n : Nat) :
    (actionEntryState s).mem.allPerm test a n = s.mem.allPerm test a n := by
  rw [action_memory, writeBytes_allPerm]

theorem read_word {m n : Memory} {a : Address}
    (same : ∀ i < 8, m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    m.read64 a = n.read64 a := by
  have byte (i : Nat) (fit : i < 8) : m.read8 (a + BitVec.ofNat 64 i) = n.read8 (a + BitVec.ofNat 64 i) := by
    unfold Memory.read8
    rw [same i fit]
  have e0 := byte 0 (by decide)
  have e1 := byte 1 (by decide)
  have e2 := byte 2 (by decide)
  have e3 := byte 3 (by decide)
  have e4 := byte 4 (by decide)
  have e5 := byte 5 (by decide)
  have e6 := byte 6 (by decide)
  have e7 := byte 7 (by decide)
  unfold Memory.read64
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

theorem action_reads {actual : Nat} {s : State} (entry : Entry actual s) :
    Discv5.Action.ARM64.scratchField (actionEntryState s) = Discv5.Action.ARM64.scratchField s ∧ Discv5.Action.ARM64.buffer (actionEntryState s) = Discv5.Action.ARM64.buffer s ∧
    Discv5.Action.ARM64.capacity (actionEntryState s) = Discv5.Action.ARM64.capacity s ∧ Discv5.Action.ARM64.used (actionEntryState s) = Discv5.Action.ARM64.used s := by
  have scratch : Discv5.Action.ARM64.scratchField (actionEntryState s) = Discv5.Action.ARM64.scratchField s := rfl
  have scratchValid : (Discv5.Action.ARM64.scratchLoan s).Valid := by
    change ((s.readReg64 .x0) + 16#64).toNat + 8 ≤ 2^64
    have bound := entry.scratchValid
    rw [BitVec.toNat_add_of_lt (show (s.readReg64 .x0).toNat + 16 < 2^64 by omega)]
    change (s.readReg64 .x0).toNat + 16 + 8 ≤ 2^64
    omega
  have scratchSame : (actionEntryState s).mem.read64 (Discv5.Action.ARM64.scratchField s) = s.mem.read64 (Discv5.Action.ARM64.scratchField s) := by
    apply read_word
    intro i hi
    apply action_cells entry
    exact (entry.stacksApart (Discv5.Action.ARM64.scratchLoan s) (by simp [readRegions])).1 _ (offset_in scratchValid hi)
  have buffer : Discv5.Action.ARM64.buffer (actionEntryState s) = Discv5.Action.ARM64.buffer s := by
    unfold Discv5.Action.ARM64.buffer
    rw [scratch]
    exact scratchSame
  have valid : (Discv5.Action.ARM64.loan s).Valid := by
    change (Region.mk (Discv5.Action.ARM64.buffer s) (Discv5.Action.ARM64.capacity s)).Valid
    rw [entry.sizeHeader]
    exact entry.bufferValid
  have countFit : 24 ≤ Discv5.Action.ARM64.capacity s := by rw [entry.sizeHeader]; have := entry.usedFits; unfold Action.bufferHeader at this; omega
  refine ⟨scratch, buffer, ?_, ?_⟩
  · unfold Discv5.Action.ARM64.capacity
    rw [buffer]
    apply congrArg BitVec.toNat
    apply read_word
    intro i hi
    apply action_cells entry
    exact (entry.stacksApart (Discv5.Action.ARM64.loan s) (by simp)).1 _ (offset_in valid (by change i < Discv5.Action.ARM64.capacity s; omega))
  · unfold Discv5.Action.ARM64.used Discv5.Action.ARM64.countField
    rw [buffer]
    apply congrArg BitVec.toNat
    apply read_word
    intro i hi
    apply action_cells entry
    refine (entry.stacksApart (Discv5.Action.ARM64.loan s) (by simp)).1 _ ?_
    have within := offset_in valid (show 16 + i < (Discv5.Action.ARM64.loan s).size by change 16 + i < Discv5.Action.ARM64.capacity s; omega)
    simpa only [Discv5.Action.ARM64.loan, BitVec.ofNat_add, ← BitVec.add_assoc] using within

private theorem image_after_setup {actual : Nat} {s : State} (entry : Entry actual s)
    (region : Region) (code : region ∈ imageRegions s) (offset : Nat) (fit : offset + 4 ≤ region.size) :
    (actionEntryState s).mem.read32 (region.base + BitVec.ofNat 64 offset) =
      s.mem.read32 (region.base + BitVec.ofNat 64 offset) := by
  apply read32_agrees
  intro i hi
  apply action_cells entry
  apply (entry.stacksApart region (by simp [readRegions, code])).1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (entry.codeValid region code) (by omega)

private theorem image_action {actual : Nat} {s : State} (entry : Entry actual s) :
    Discv5.Action.ARM64.ImageLoaded (actionPC s.pc) (actionEntryState s).mem := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.actionImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rw [action_permission]
    exact exec
  · rw [← word]
    exact image_after_setup entry (actionCode s) (by simp [imageRegions]) (4 * i.val) (by
      change 4 * i.val + 4 ≤ 140
      have := i.isLt
      omega)

private theorem image_zero {actual : Nat} {s : State} (entry : Entry actual s) :
    Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (actionPC s.pc)) (actionEntryState s).mem := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.zeroImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rw [action_permission]
    exact exec
  · rw [← word]
    exact image_after_setup entry (zeroCode s) (by simp [imageRegions]) (4 * i.val) (by
      change 4 * i.val + 4 ≤ 40
      have := i.isLt
      omega)


theorem action_layout {actual : Nat} {s : State} (entry : Entry actual s) :
    (actionPC s.pc).toNat = s.pc.toNat - 4128 ∧
    (Discv5.Action.ARM64.childBase (actionPC s.pc)).toNat = s.pc.toNat - 10448 ∧
    (actionResume s.pc).toNat = s.pc.toNat + 60 := by
  have low := entry.codeBelow
  have a : (actionPC s.pc).toNat = s.pc.toNat - 4128 :=
    BitVec.toNat_sub_of_le (show 4128 ≤ s.pc.toNat by omega)
  have z : (Discv5.Action.ARM64.childBase (actionPC s.pc)).toNat = s.pc.toNat - 10448 := by
    unfold Discv5.Action.ARM64.childBase
    rw [BitVec.toNat_sub_of_le (show 6320 ≤ (actionPC s.pc).toNat by omega), a]
    change s.pc.toNat - 4128 - 6320 = s.pc.toNat - 10448
    omega
  have room : s.pc.toNat + 140 ≤ 2^64 := entry.codeValid (callerCode s) (by simp [imageRegions])
  have ret : (actionResume s.pc).toNat = s.pc.toNat + 60 :=
    BitVec.toNat_add_of_lt (show s.pc.toNat + 60 < 2^64 by omega)
  exact ⟨a, z, ret⟩

theorem record_length_bounds (n : Nat) : 56 + n ≤ length n ∧ length n ≤ 63 + n ∧ length n % 8 = 0 := by
  unfold length dataOffset
  omega

theorem request_size {actual : Nat} {s : State} (entry : Entry actual s) :
    Discv5.Action.ARM64.size (actionEntryState s) = length (cachedLength s) := by
  change (BitVec.ofNat 64 (length (cachedLength s))).toNat = _
  have huge := (record_length_bounds (cachedLength s)).2.1
  have finite := entry.lengthLimit
  change cachedLength s ≤ 300 at finite
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem action_caller {actual : Nat} {s : State} (entry : Entry actual s) :
    Discv5.Action.ARM64.Entry actual (actionEntryState s) := by
  let u := actionEntryState s
  obtain ⟨scratch, buffer, capacity, used⟩ := action_reads entry
  obtain ⟨apc, zpc, rpc⟩ := action_layout entry
  have lower := entry.codeBelow
  have sp := stack_pointer_nat entry
  have frames : Discv5.Action.ARM64.frame u = actionStack s := by
    change Region.mk (s.sp - 96#64 - 96#64) 96 = Region.mk (s.sp - 192#64) 96
    rw [BitVec.sub_sub]
    rfl
  have exactLoan : Discv5.Action.ARM64.loan u = Discv5.Action.ARM64.loan s := by
    unfold Discv5.Action.ARM64.loan
    rw [buffer, capacity]
  have exactScratch : Discv5.Action.ARM64.scratchLoan u = Discv5.Action.ARM64.scratchLoan s := by
    unfold Discv5.Action.ARM64.scratchLoan
    rw [scratch]
  have count : Discv5.Action.ARM64.countField u = Discv5.Action.ARM64.countField s := by
    unfold Discv5.Action.ARM64.countField
    rw [buffer]
  have resume : Discv5.Action.ARM64.continuation u = actionResume s.pc := rfl
  have edge := entry.callerImage (15 : Site)
  have internal (a : Address) (inside : (callerCode s).Contains a) :
      ¬ (actionCode s).Contains a ∧ ¬ (zeroCode s).Contains a := by
    change s.pc.toNat ≤ a.toNat ∧ a.toNat < s.pc.toNat + 140 at inside
    constructor
    · change ¬ ((actionPC s.pc).toNat ≤ a.toNat ∧ a.toNat < (actionPC s.pc).toNat + 140)
      omega
    · change ¬ ((Discv5.Action.ARM64.childBase (actionPC s.pc)).toNat ≤ a.toNat ∧
          a.toNat < (Discv5.Action.ARM64.childBase (actionPC s.pc)).toNat + 40)
      omega
  refine {
    running := entry.running
    callerImage := image_action entry
    calleeImage := image_zero entry
    callerValid := entry.codeValid (actionCode s) (by simp [imageRegions])
    childValid := entry.codeValid (zeroCode s) (by simp [imageRegions])
    childBelow := by change 6320 ≤ (actionPC s.pc).toNat; omega
    distinctCode := ?_
    stackLower := by change 96 ≤ (stack s).base.toNat; rw [sp]; have := entry.stackLower; omega
    stackAligned := stack_aligned entry
    stackReadable := ?_
    stackWritable := ?_
    inputAddressValid := entry.scratchValid
    scratchReadable := ?_
    countReadable := ?_
    sizeReadable := ?_
    scratchAligned := scratch.symm ▸ entry.scratchAligned
    bufferAligned := buffer.symm ▸ entry.bufferAligned
    bufferValid := buffer.symm ▸ entry.bufferValid
    sizeHeader := capacity.trans entry.sizeHeader
    usedFits := used.symm ▸ entry.usedFits
    usedAligned := used.symm ▸ entry.usedAligned
    requestFitsHeader := by rw [request_size entry]; unfold Action.actionHeader; have := (record_length_bounds (cachedLength s)).1; omega
    requestAligned := by rw [request_size entry]; exact (record_length_bounds _).2.2
    bufferWritable := ?_
    frameApart := ?_
    bufferApart := ?_
    continuationAligned := edge.1
    continuationExec := ?_
    continuationOutside := ?_
    continuationStable := ?_
  }
  · intro a hit other
    change (actionCode s).Contains a at hit
    change (zeroCode s).Contains a at other
    change (actionPC s.pc).toNat ≤ a.toNat ∧ a.toNat < (actionPC s.pc).toNat + 140 at hit
    change (Discv5.Action.ARM64.childBase (actionPC s.pc)).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.Action.ARM64.childBase (actionPC s.pc)).toNat + 40 at other
    omega
  · intro i hi
    rw [frames]
    rw [action_memory]
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    exact entry.actionStackRead i hi
  · rw [frames]
    unfold Memory.canWrite
    rw [action_permission]
    exact entry.actionStackWrite
  · rw [scratch]
    rw [action_memory]
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    exact entry.scratchRead
  · rw [count]
    rw [action_memory]
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    exact entry.countRead
  · rw [buffer]
    rw [action_memory]
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    exact entry.capacityRead
  · rw [buffer]
    unfold Memory.canWrite
    rw [action_permission]
    exact entry.bufferWrite
  · rw [frames, exactLoan, exactScratch]
    intro a atStack
    exact ⟨fun hit => (entry.stacksApart (actionCode s) (by simp [readRegions, imageRegions])).2 a hit atStack,
      fun hit => (entry.stacksApart (zeroCode s) (by simp [readRegions, imageRegions])).2 a hit atStack,
      fun hit => (entry.stacksApart (Discv5.Action.ARM64.scratchLoan s) (by simp [readRegions])).2 a hit atStack,
      fun hit => (entry.stacksApart (Discv5.Action.ARM64.loan s) (by simp)).2 a hit atStack⟩
  · rw [exactLoan, exactScratch]
    intro a atBuffer
    exact ⟨fun hit => entry.bufferApart (actionCode s) (by simp [readRegions, imageRegions]) a hit atBuffer,
      fun hit => entry.bufferApart (zeroCode s) (by simp [readRegions, imageRegions]) a hit atBuffer,
      fun hit => entry.bufferApart (Discv5.Action.ARM64.scratchLoan s) (by simp [readRegions]) a hit atBuffer⟩
  · rw [resume]
    unfold Memory.canExec
    rw [action_permission]
    exact edge.2.1
  · rw [resume]
    exact internal _ (offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by decide : 60 < 140))
  · rw [resume, frames, exactLoan]
    intro i fit
    have within : (callerCode s).Contains (actionResume s.pc + BitVec.ofNat 64 i) := by
      simp only [actionResume, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply offset_in (entry.codeValid (callerCode s) (by simp [imageRegions]))
      change 4 * 15 + i < 140
      omega
    exact ⟨(entry.stacksApart (callerCode s) (by simp [readRegions, imageRegions])).2 _ within,
      entry.bufferApart (callerCode s) (by simp [readRegions, imageRegions]) _ within⟩

abbrev CheckedAction := Equal Discv5.Action.ARM64.requirements

theorem invoke_action {actual : Nat} {s : State} (checked : CheckedAction) (entry : Entry actual s) :
    ∃ t trace, Discv5.Action.ARM64.Completed (actionEntryState s) t trace ∧
      trace.length ≤ 39 + 4 * length (cachedLength s) ∧
      Discv5.Action.ARM64.Result (actionEntryState s) t ∧
      t.pc = actionResume s.pc ∧ t.status = .Running ∧ t.sp = (stack s).base ∧
      t.readReg64 (.gpr 19) = byteList s ∧ t.readReg64 (.gpr 20) = s.mem.read64 (lengthField s) ∧ t.readReg64 (.gpr 28) = scratch s ∧
      (∀ a, t.mem.perm a = s.mem.perm a) := by
  let u := actionEntryState s
  have valid := action_caller entry
  obtain ⟨t, trace, complete, retirements, _⟩ := checked.termination actual u valid
  obtain ⟨pc, run, sp, regs⟩ := checked.abi actual u t trace valid complete
  have permissions := (checked.memorySafety actual u t trace valid complete).2.2
  have origin : ∀ a, u.mem.perm a = s.mem.perm a := by
    intro a
    change (actionEntryState s).mem.perm a = _
    rw [action_memory]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  exact ⟨t, trace, complete, by
    change trace.length ≤ 39 + 4 * Discv5.Action.ARM64.size (actionEntryState s) at retirements
    rwa [request_size entry] at retirements, checked.reference actual u t trace valid complete, pc, run, sp,
    regs 19 (by decide) (by decide) (by decide) (by decide),
    regs 20 (by decide) (by decide) (by decide) (by decide), regs 28 (by decide) (by decide) (by decide) (by decide), fun a => (permissions a).trans (origin a)⟩

end Discv5.EmitFound.ARM64
