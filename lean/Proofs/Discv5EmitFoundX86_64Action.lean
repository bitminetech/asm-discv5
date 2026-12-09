import Proofs.Discv5EmitFoundX86_64Prepare
import Requirements.Discv5ActionX86_64
import Proofs.Discv5ActionX86_64Reserve

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less spills writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span)

attribute [local irreducible] byteList

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem action_spill (s : Cpu) : (actionEntryState s).mem =
    (spills s 6).writeSize .q (spillAddress s 8) (actionResume s.rip) := rfl

theorem action_frame {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s)
    (a : Address) (away : ¬(stack s).Contains a) : (actionEntryState s).mem.read a = s.mem.read a := by
  rw [action_spill]
  unfold Mem.writeSize
  rw [writeN_outside, spill_outside entry 6 (by decide) away]
  intro i hi eq
  exact away (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)

theorem footprint {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s)
    (r : Region) (member : r ∈ Discv5.Action.X86_64.loan s :: readRegions s) :
    ∀ a, r.Contains a → (actionEntryState s).mem.read a = s.mem.read a :=
  fun a inside => action_frame entry a ((entry.stacksApart r member).1 a inside)

theorem decoded_entry {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    Discv5.Action.X86_64.scratchField (actionEntryState s) = Discv5.Action.X86_64.scratchField s ∧
    Discv5.Action.X86_64.buffer (actionEntryState s) = Discv5.Action.X86_64.buffer s ∧
    Discv5.Action.X86_64.capacity (actionEntryState s) = Discv5.Action.X86_64.capacity s ∧
    Discv5.Action.X86_64.used (actionEntryState s) = Discv5.Action.X86_64.used s := by
  have scratch : Discv5.Action.X86_64.scratchField (actionEntryState s) = Discv5.Action.X86_64.scratchField s := rfl
  have scratchValid : (Discv5.Action.X86_64.scratchLoan s).Valid := by
    have ctx := entry.contextValid
    change (s.regs.rdi + 16#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add_of_lt (show s.regs.rdi.toNat + 16 < 2^64 by omega)]
    change s.regs.rdi.toNat + 16 + 8 ≤ 2^64
    omega
  have bound : (Discv5.Action.X86_64.loan s).Valid := by
    unfold Discv5.Action.X86_64.loan
    rw [entry.capacityHeader]
    exact entry.bufferValid
  have header : 24 ≤ Discv5.Action.X86_64.capacity s := by
    rw [entry.capacityHeader]
    have := entry.usedFits
    unfold Action.bufferHeader at this
    omega
  have buffer : Discv5.Action.X86_64.buffer (actionEntryState s) = Discv5.Action.X86_64.buffer s := by
    unfold Discv5.Action.X86_64.buffer
    rw [scratch]
    exact read_word_unchanged _ (fun i hi => footprint entry (Discv5.Action.X86_64.scratchLoan s)
      (by simp [readRegions]) _ (offset_in scratchValid hi))
  refine ⟨scratch, buffer, ?_, ?_⟩
  · unfold Discv5.Action.X86_64.capacity
    rw [buffer]
    apply congrArg BitVec.toNat
    exact read_word_unchanged _ (fun i hi => footprint entry (Discv5.Action.X86_64.loan s) (by simp) _
      (offset_in bound (by change i < Discv5.Action.X86_64.capacity s; omega)))
  · unfold Discv5.Action.X86_64.used Discv5.Action.X86_64.countField
    rw [buffer]
    apply congrArg BitVec.toNat
    exact read_word_unchanged _ (fun i hi => footprint entry (Discv5.Action.X86_64.loan s) (by simp) _
      (group_span bound (off := 16) (n := 8) header i hi))

theorem action_continuation (s : Cpu) :
    Discv5.Action.X86_64.continuation (actionEntryState s) = actionResume s.rip := by
  change (actionEntryState s).mem.readSize .q (spillAddress s 8) = _
  rw [action_spill, read_write_word]

theorem action_layout {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    (actionPC s.rip).toNat = s.rip.toNat - 3712 ∧ (zeroPC s.rip).toNat = s.rip.toNat - 10176 := by
  have low := entry.codeBelow
  have apc : (actionPC s.rip).toNat = s.rip.toNat - 3712 :=
    BitVec.toNat_sub_of_le (show 3712 ≤ s.rip.toNat by omega)
  refine ⟨apc, ?_⟩
  unfold zeroPC Discv5.Action.X86_64.target
  rw [BitVec.toNat_sub_of_le (show 6464 ≤ (actionPC s.rip).toNat by omega), apc]
  change s.rip.toNat - 3712 - 6464 = s.rip.toNat - 10176
  omega

theorem action_entry {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    Discv5.Action.X86_64.Entry g actual (actionEntryState s) := by
  let u := actionEntryState s
  obtain ⟨scratch, buffer, capacity, count⟩ := decoded_entry entry
  obtain ⟨actNat, zeroNat⟩ := action_layout entry
  have frame : Discv5.Action.X86_64.stack u = actionStack s := by
    change Region.mk (s.regs.rsp - 64#64 - 64#64) 64 = Region.mk (s.regs.rsp - 128#64) 64
    rw [BitVec.sub_sub]
    rfl
  have loan : Discv5.Action.X86_64.loan u = Discv5.Action.X86_64.loan s := by
    unfold Discv5.Action.X86_64.loan
    rw [buffer, capacity]
  have scratchLoan : Discv5.Action.X86_64.scratchLoan u = Discv5.Action.X86_64.scratchLoan s := by
    unfold Discv5.Action.X86_64.scratchLoan
    rw [scratch]
  have ret := action_continuation s
  have spNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 64 :=
    BitVec.toNat_sub_of_le (show 64 ≤ s.regs.rsp.toNat from Nat.le_trans (by decide) entry.stackLower)
  have low := entry.stackLower
  have below := entry.codeBelow
  have spMax := s.regs.rsp.isLt
  have callerRet : (callerCode s).Contains (actionResume s.rip) :=
    offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by decide : 46 < 116)
  refine {
    running := entry.running
    forward := entry.forward
    image := ?_
    childImage := ?_
    callerValid := entry.codeValid (actionCode s) (by simp [imageRegions])
    childValid := entry.codeValid (zeroCode s) (by simp [imageRegions])
    targetBelow := by change 6464 ≤ (actionPC s.rip).toNat; omega
    codeApart := ?_
    stackLower := by rw [spNat]; omega
    stackAligned := by rw [spNat]; have := entry.stackAligned; omega
    returnValid := by change u.regs.rsp.toNat + 8 ≤ 2^64; rw [spNat]; omega
    resumedSPCanonical := ?_
    returnCanonical := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ callerRet).2
    returnExec := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ callerRet).1
    returnApart := ?_
    codeGrant := ?_
    writeStack := ?_
    readReturn := ?_
    contextValid := entry.contextValid
    readContext := ?_
    bufferValid := buffer.symm ▸ entry.bufferValid
    capacityHeader := capacity.trans entry.capacityHeader
    usedFits := count.symm ▸ entry.usedFits
    requestHeader := by rw [request_size entry]; change 16 ≤ _; have h := (record_length_bounds (cachedLength s)).1; omega
    requestAligned := by rw [request_size entry]; exact (record_length_bounds _).2.2
    usedAligned := count.symm ▸ entry.usedAligned
    actionGrant := loan.symm ▸ entry.actionGrant
    stackApart := ?_
    bufferApart := ?_
  }
  · unfold Discv5.Action.X86_64.ImageLoaded
    change Discv5.Action.X86_64.memoryImage (actionPC s.rip) u.mem = _
    rw [← entry.actionImage]
    unfold Discv5.Action.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (footprint entry (actionCode s) (by simp [readRegions, imageRegions]) _
      (offset_in (entry.codeValid (actionCode s) (by simp [imageRegions])) (List.mem_range.mp hi)))
  · unfold Discv5.Zero.X86_64.ImageLoaded
    change Discv5.Zero.X86_64.memoryImage (zeroPC s.rip) u.mem = _
    rw [← entry.zeroImage]
    unfold Discv5.Zero.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (footprint entry (zeroCode s) (by simp [readRegions, imageRegions]) _
      (offset_in (entry.codeValid (zeroCode s) (by simp [imageRegions])) (List.mem_range.mp hi)))
  · intro a ha hz
    change (actionPC s.rip).toNat ≤ a.toNat ∧ a.toNat < (actionPC s.rip).toNat + 100 at ha
    change (zeroPC s.rip).toNat ≤ a.toNat ∧ a.toNat < (zeroPC s.rip).toNat + 11 at hz
    omega
  · change canonical (spillAddress s 8 + 8#64) = true
    have next : spillAddress s 8 + 8#64 = spillAddress s 7 := by
      rw [← spill_one_less s 7, BitVec.sub_add_cancel]
    rw [next]
    have owned := spill_span entry (n := 7) (by decide) (by decide) 0 (by decide)
    rw [BitVec.add_zero] at owned
    exact (entry.stackGrant _ (.inl owned)).2.2
  · rw [ret, frame, loan]
    have callerLower : s.rip.toNat ≤ (actionResume s.rip).toNat := callerRet.1
    refine ⟨?_, ?_, (entry.stacksApart (callerCode s) (by simp [readRegions, imageRegions])).2 _ callerRet,
      entry.bufferApart (callerCode s) (by simp [readRegions, imageRegions]) _ callerRet⟩
    · intro h
      change (actionPC s.rip).toNat ≤ (actionResume s.rip).toNat ∧
        (actionResume s.rip).toNat < (actionPC s.rip).toNat + 100 at h
      omega
    · intro h
      change (zeroPC s.rip).toNat ≤ (actionResume s.rip).toNat ∧
        (actionResume s.rip).toNat < (zeroPC s.rip).toNat + 11 at h
      omega
  · intro a h
    exact h.elim (entry.codeGrant (actionCode s) (by simp [imageRegions]) a)
      (entry.codeGrant (zeroCode s) (by simp [imageRegions]) a)
  · rw [frame]
    exact fun a h => entry.stackGrant a (.inr h)
  · intro a h
    have outer : (stack s).Contains a := by
      change u.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < u.regs.rsp.toNat + 8 at h
      change u.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < u.regs.rsp.toNat + 64
      omega
    have grant := entry.stackGrant a (.inl outer)
    exact ⟨grant.1, grant.2.2⟩
  · rw [scratchLoan]
    exact entry.readGrant (Discv5.Action.X86_64.scratchLoan s) (by simp)
  · rw [frame, scratchLoan, loan]
    intro a h
    refine ⟨fun z => (entry.stacksApart (actionCode s) (by simp [readRegions, imageRegions])).2 a z h,
      fun z => (entry.stacksApart (zeroCode s) (by simp [readRegions, imageRegions])).2 a z h,
      fun z => (entry.stacksApart (Discv5.Action.X86_64.scratchLoan s) (by simp [readRegions])).2 a z h,
      fun z => (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).2 a z h, ?_⟩
    change (s.regs.rsp - 128#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 128#64).toNat + 64 at h
    rw [BitVec.toNat_sub_of_le low] at h
    change s.regs.rsp.toNat - 128 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 128 + 64 at h
    intro slot
    change u.regs.rsp.toNat ≤ a.toNat ∧ _ at slot
    omega
  · rw [loan, scratchLoan]
    intro a h
    refine ⟨fun z => entry.bufferApart (actionCode s) (by simp [readRegions, imageRegions]) a z h,
      fun z => entry.bufferApart (zeroCode s) (by simp [readRegions, imageRegions]) a z h,
      fun z => entry.bufferApart (Discv5.Action.X86_64.scratchLoan s) (by simp [readRegions]) a z h, ?_⟩
    intro z
    have outer : (stack s).Contains a := by
      change u.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < u.regs.rsp.toNat + 8 at z
      change u.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < u.regs.rsp.toNat + 64
      omega
    exact (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a h outer

end Discv5.EmitFound.X86_64
