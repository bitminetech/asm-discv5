import Proofs.Discv5EmitFoundX86_64RecordSetup

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spills writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span region_subset)
attribute [local irreducible] byteList
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem record_continuation (s v : Cpu) :
    Discv5.Copy.X86_64.continuation (recordEntryState s v) = copyResume s.rip := by
  change (v.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).readSize .q (spillAddress s 8) = _
  rw [read_write_word]

theorem record_dest {s v : Cpu} (out : v.regs.r12 = (actionBytes s).base) :
    (recordEntryState s v).regs.rdi = (actionBytes s).base + 56#64 := by
  change v.regs.r12 + 56#64 = _
  rw [out]

theorem record_frame {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (written : AuthorityFrame s v.mem) : AuthorityFrame s (recordEntryState s v).mem := by
  intro a stack nested loan
  change (v.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = s.mem.read a
  unfold Mem.writeSize
  rw [writeN_outside, written a stack nested loan]
  intro i hi eq
  exact stack (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)

theorem record_destination_subset {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r12 = (actionBytes s).base)
    (lengthReg : v.regs.rbp = s.mem.readSize .q (lengthField s)) :
    ∀ a, (Discv5.Copy.X86_64.destination (recordEntryState s v)).Contains a → (actionBytes s).Contains a := by
  have dest : Discv5.Copy.X86_64.destination (recordEntryState s v) = ⟨(actionBytes s).base + 56#64,cachedLength s⟩ := by
    unfold Discv5.Copy.X86_64.destination
    rw [record_dest out]
    exact congrArg (fun n => Region.mk ((actionBytes s).base + 56#64) n) (congrArg BitVec.toNat lengthReg)
  rw [dest]
  exact region_subset (group_span (action_valid entry fits) (off := 56) (n := cachedLength s) (record_length_bounds _).1)

theorem record_entry {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.r12 = (actionBytes s).base) (source : v.regs.rbx = byteList s)
    (offset : v.mem.readSize .q (offsetField s) = cachedOffset s)
    (lengthReg : v.regs.rbp = s.mem.readSize .q (lengthField s))
    (live : v.ms = none) (direction : v.flags.df = false)
    (frame : AuthorityFrame s (recordEntryState s v).mem) :
    Discv5.Copy.X86_64.Entry (copyGrants g) (recordEntryState s v) := by
  let c := recordEntryState s v
  have dst := record_dest out
  have src : Discv5.Copy.X86_64.source c = input s := by
    change Region.mk (v.mem.readSize .q (v.regs.rbx + 8#64) + v.regs.rbx) v.regs.rbp.toNat = input s
    rw [source, show byteList s + 8#64 = offsetField s from rfl, offset, lengthReg]
    unfold input
    rw [BitVec.add_comm]
    rfl
  have dest : Discv5.Copy.X86_64.destination c = ⟨(actionBytes s).base + 56#64,cachedLength s⟩ := by
    unfold Discv5.Copy.X86_64.destination
    rw [dst]
    exact congrArg (fun n => Region.mk ((actionBytes s).base + 56#64) n) (congrArg BitVec.toNat lengthReg)
  have ret := record_continuation s v
  have span := fun a => record_destination_subset entry fits out lengthReg a
  have rsp : c.regs.rsp.toNat = s.regs.rsp.toNat - 64 := spill_nat entry (by decide : 8 ≤ 8)
  have start := entry.stackLower
  have upper := s.regs.rsp.isLt
  have returnIn : (callerCode s).Contains (copyResume s.rip) :=
    offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by decide : 101 < 116)
  have copyLoc : (copyPC s.rip).toNat = s.rip.toNat - 10192 := BitVec.toNat_sub_of_le entry.codeBelow
  have slot : ∀ a, (Discv5.Copy.X86_64.stack c).Contains a → (stack s).Contains a := by
    intro a h
    change c.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < c.regs.rsp.toNat + 8 at h
    change c.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < c.regs.rsp.toNat + 64
    omega
  refine {
    loaded := ?_
    live := live
    dfClear := direction
    codeValid := entry.codeValid (copyCode s) (by simp [imageRegions])
    sourceValid := src.symm ▸ entry.readValid (input s) (by simp)
    destinationValid := ?_
    stackValid := by change c.regs.rsp.toNat + 8 ≤ 2^64; rw [rsp]; omega
    separate := ?_
    separateCode := ?_
    separateStack := ?_
    stackAligned := by rw [rsp]; have := entry.stackAligned; omega
    canonicalReturn := by rw [ret]; exact site_canonical entry 27
    externalReturn := ?_
    returnExecutable := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ returnIn).1
    codeGrant := fun a h => (entry.codeGrant (copyCode s) (by simp [imageRegions]) a h).1
    sourceGrant := fun a h => (entry.readGrant (input s) (by simp) a (src ▸ h)).1
    stackGrant := fun a h => (entry.stackGrant a (.inl (slot a h))).1
    destinationGrant := fun a h => (entry.actionGrant a (action_in_loan entry fits a (span a h))).2.1
  }
  · unfold Discv5.Copy.X86_64.ImageLoaded
    change Discv5.Copy.X86_64.memoryImage (copyPC s.rip) c.mem = _
    rw [← entry.copyImage]
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (read_out_of_loan entry frame (copyCode s) (by simp [readRegions, imageRegions]) _
      (offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) (List.mem_range.mp hi)))
  · rw [dest]
    have valid := action_valid entry fits
    change (actionBytes s).base.toNat + length (cachedLength s) ≤ 2^64 at valid
    change ((actionBytes s).base + 56#64).toNat + cachedLength s ≤ 2^64
    have permitted := (record_length_bounds (cachedLength s)).1
    by_cases empty : cachedLength s = 0
    · rw [empty, Nat.add_zero]
      exact Nat.le_of_lt (BitVec.isLt _)
    · rw [BitVec.toNat_add_of_lt (show (actionBytes s).base.toNat + 56 < 2^64 by omega)]
      change (actionBytes s).base.toNat + 56 + cachedLength s ≤ 2^64
      omega
  · intro a inputHere outputHere
    exact entry.bufferApart (input s) (by simp [readRegions]) a (src ▸ inputHere)
      (action_in_loan entry fits a (span a outputHere))
  · intro a codeHere outputHere
    exact entry.bufferApart (copyCode s) (by simp [readRegions, imageRegions]) a codeHere
      (action_in_loan entry fits a (span a outputHere))
  · intro a slotHere outputHere
    exact (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a
      (action_in_loan entry fits a (span a outputHere)) (slot a slotHere)
  · rw [ret]
    intro h
    change (copyPC s.rip).toNat ≤ (copyResume s.rip).toNat ∧
      (copyResume s.rip).toNat < (copyPC s.rip).toNat + 9 at h
    have below := entry.codeBelow
    have afterBody := returnIn.1
    change s.rip.toNat ≤ (copyResume s.rip).toNat at afterBody
    omega

end Discv5.EmitFound.X86_64
