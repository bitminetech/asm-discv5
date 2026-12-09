import Proofs.Discv5EmitFoundX86_64Reject
import Proofs.Discv5EmitFoundX86_64Identifier
import Proofs.Discv5CopyX86_64

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spills writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span region_subset)

attribute [local irreducible] byteList

set_option maxRecDepth 8000
set_option maxHeartbeats 1050000

def copyGrants (g : Grants) : Discv5.Copy.X86_64.Grants :=
  ⟨g.executable, g.readable, g.writable⟩

abbrev CheckedCopy := Equal Discv5.Copy.X86_64.requirements

theorem read_out_of_loan {g : Grants} {actual : Nat} {s : Cpu} {m : Mem}
    (entry : Entry g actual s) (known : AuthorityFrame s m) (r : Region) (member : r ∈ readRegions s) :
    ∀ a, r.Contains a → m.read a = s.mem.read a := by
  intro a h
  exact known a ((entry.stacksApart r (by simp [member])).1 a h) ((entry.stacksApart r (by simp [member])).2 a h) (entry.bufferApart r member a h)

theorem stored_memory {s v : Cpu} (out : v.regs.rax = (actionBytes s).base) :
    (lengthStore s v).mem = v.mem.writeSize .q ((actionBytes s).base + 48#64) v.regs.rbp := by
  change v.mem.writeSize .q (v.regs.rax + 48#64) v.regs.rbp = _
  rw [out]

theorem id_payload_frame {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (frame : AuthorityFrame s v.mem) (out : v.regs.rax = (actionBytes s).base) :
    AuthorityFrame s (lengthStore s v).mem := by
  rw [stored_memory out]
  intro a stack nested loan
  unfold Mem.writeSize
  rw [writeN_outside, frame _ stack nested loan]
  intro i hi eq
  have inside : (actionBytes s).Contains (((actionBytes s).base + 48#64) + BitVec.ofNat 64 i) :=
    group_span (action_valid entry fits) (off := 48) (n := 8) (by change 48 + 8 ≤ length (cachedLength s); have := (record_length_bounds (cachedLength s)).1; omega) i hi
  exact loan (eq ▸ action_in_loan entry fits _ inside)

theorem id_continuation (s v : Cpu) :
    Discv5.Copy.X86_64.continuation (idEntryState s v) = idResume s.rip := by
  change (((lengthStore s v).mem).writeSize .q (spillAddress s 8) (idResume s.rip)).readSize .q (spillAddress s 8) = _
  rw [read_write_word]

theorem id_dest {s v : Cpu} (out : v.regs.rax = (actionBytes s).base) :
    (idEntryState s v).regs.rdi = (actionBytes s).base + 16#64 := by
  change v.regs.rax + 16#64 = _
  rw [out]

theorem id_frame {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (written : AuthorityFrame s (lengthStore s v).mem) : AuthorityFrame s (idEntryState s v).mem := by
  intro a stack nested loan
  change (((lengthStore s v).mem).writeSize .q (spillAddress s 8) (idResume s.rip)).read a = s.mem.read a
  unfold Mem.writeSize
  rw [writeN_outside, written a stack nested loan]
  intro i hi eq
  exact stack (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)

theorem id_destination_subset {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.rax = (actionBytes s).base)
    : ∀ a, (Discv5.Copy.X86_64.destination (idEntryState s v)).Contains a → (actionBytes s).Contains a := by
  have dest : Discv5.Copy.X86_64.destination (idEntryState s v) = ⟨(actionBytes s).base + 16#64,32⟩ := by
    unfold Discv5.Copy.X86_64.destination
    rw [id_dest out]
    rfl
  rw [dest]
  exact region_subset (group_span (action_valid entry fits) (off := 16) (n := 32) (by change 16 + 32 ≤ length (cachedLength s); have h := (record_length_bounds (cachedLength s)).1; omega))

theorem id_entry {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base) (source : v.regs.r15 = s.regs.rdi)
    (live : v.ms = none) (direction : v.flags.df = false)
    (frame : AuthorityFrame s (idEntryState s v).mem) :
    Discv5.Copy.X86_64.Entry (copyGrants g) (idEntryState s v) := by
  let c := idEntryState s v
  have dst := id_dest out
  have src : Discv5.Copy.X86_64.source c = idLoan s := by
    change Region.mk (v.regs.r15 + 2264#64) 32 = idLoan s
    rw [source]
    rfl
  have dest : Discv5.Copy.X86_64.destination c = ⟨(actionBytes s).base + 16#64,32⟩ := by
    unfold Discv5.Copy.X86_64.destination
    rw [dst]
    rfl
  have ret := id_continuation s v
  have span := fun a => id_destination_subset entry fits out a
  have rsp : c.regs.rsp.toNat = s.regs.rsp.toNat - 64 := spill_nat entry (by decide : 8 ≤ 8)
  have start := entry.stackLower
  have upper := s.regs.rsp.isLt
  have returnIn : (callerCode s).Contains (idResume s.rip) :=
    offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by decide : 81 < 116)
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
    sourceValid := src.symm ▸ entry.readValid (idLoan s) (by simp)
    destinationValid := ?_
    stackValid := by change c.regs.rsp.toNat + 8 ≤ 2^64; rw [rsp]; omega
    separate := ?_
    separateCode := ?_
    separateStack := ?_
    stackAligned := by rw [rsp]; have := entry.stackAligned; omega
    canonicalReturn := by rw [ret]; exact site_canonical entry 22
    externalReturn := ?_
    returnExecutable := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ returnIn).1
    codeGrant := fun a h => (entry.codeGrant (copyCode s) (by simp [imageRegions]) a h).1
    sourceGrant := fun a h => (entry.readGrant (idLoan s) (by simp) a (src ▸ h)).1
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
    change ((actionBytes s).base + 16#64).toNat + 32 ≤ 2^64
    have permitted := (record_length_bounds (cachedLength s)).1
    rw [BitVec.toNat_add_of_lt (show (actionBytes s).base.toNat + 16 < 2^64 by omega)]
    change (actionBytes s).base.toNat + 16 + 32 ≤ 2^64
    omega
  · intro a inputHere outputHere
    exact entry.bufferApart (idLoan s) (by simp [readRegions]) a (src ▸ inputHere)
      (action_in_loan entry fits a (span a outputHere))
  · intro a codeHere outputHere
    exact entry.bufferApart (copyCode s) (by simp [readRegions, imageRegions]) a codeHere
      (action_in_loan entry fits a (span a outputHere))
  · intro a slotHere outputHere
    exact (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a
      (action_in_loan entry fits a (span a outputHere)) (slot a slotHere)
  · rw [ret]
    intro h
    change (copyPC s.rip).toNat ≤ (idResume s.rip).toNat ∧
      (idResume s.rip).toNat < (copyPC s.rip).toNat + 9 at h
    have below := entry.codeBelow
    have afterBody := returnIn.1
    change s.rip.toNat ≤ (idResume s.rip).toNat at afterBody
    omega

end Discv5.EmitFound.X86_64
