import Proofs.Discv5SendPacketX86_64Payload
import Proofs.Discv5CopyX86_64

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spills writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span region_subset)

set_option maxRecDepth 6500
set_option maxHeartbeats 1050000

def copyGrants (g : Grants) : Discv5.Copy.X86_64.Grants :=
  ⟨g.executable, g.readable, g.writable⟩

abbrev CheckedCopy := Equal Discv5.Copy.X86_64.requirements

theorem stack_apart {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (a : Address)
    (inside : (stack s).Contains a) : ¬(actionStack s).Contains a := by
  intro h
  have low := entry.stackLower
  have a64 : (s.regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 64 :=
    BitVec.toNat_sub_of_le (show 64 ≤ s.regs.rsp.toNat by omega)
  have a128 : (s.regs.rsp - 128#64).toNat = s.regs.rsp.toNat - 128 := BitVec.toNat_sub_of_le low
  change (s.regs.rsp - 64#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 64#64).toNat + 64 at inside
  change (s.regs.rsp - 128#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 128#64).toNat + 64 at h
  omega

theorem read_out_of_loan {g : Grants} {actual : Nat} {s : Cpu} {m : Mem}
    (entry : Entry g actual s) (known : AuthorityFrame s m) (r : Region) (member : r ∈ readRegions s) :
    ∀ a, r.Contains a → m.read a = s.mem.read a := by
  intro a h
  exact known a ((entry.stacksApart r (by simp [member])).1 a h) ((entry.stacksApart r (by simp [member])).2 a h) (entry.bufferApart r member a h)

theorem payload_frame {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (frame : AuthorityFrame s v.mem) (out : v.regs.r13 = (actionBytes s).base) :
    AuthorityFrame s (lengthStored s v).mem := by
  change AuthorityFrame s (v.mem.writeSize .q (v.regs.r13 + 48#64) v.regs.r12)
  rw [out]
  intro a stack nested loan
  unfold Mem.writeSize
  rw [writeN_outside, frame _ stack nested loan]
  intro i hi eq
  have inside : (actionBytes s).Contains (((actionBytes s).base + 48#64) + BitVec.ofNat 64 i) :=
    group_span (action_valid entry fits) (off := 48) (n := 8) (by
      change 48 + 8 ≤ length (packetLength s)
      have := (packet_length_bounds (packetLength s)).1
      omega) i hi
  exact loan (eq ▸ action_in_loan entry fits _ inside)

theorem call_continuation (s v : Cpu) (resume : Address) :
    Discv5.Copy.X86_64.continuation (copyCall s v resume) = resume := by
  change (v.mem.writeSize .q (spillAddress s 8) resume).readSize .q (spillAddress s 8) = resume
  rw [read_write_word]

theorem call_frame {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (resume : Address) (known : AuthorityFrame s v.mem) : AuthorityFrame s (copyCall s v resume).mem := by
  intro a stack nested loan
  change (v.mem.writeSize .q (spillAddress s 8) resume).read a = s.mem.read a
  unfold Mem.writeSize
  rw [writeN_outside, known a stack nested loan]
  intro i hi eq
  exact stack (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)

theorem copy_entry {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s) (fits : Fits s)
    (source : Region) (member : source ∈ [endpoint s, lengthWord s, input s, returnSlot s])
    (i : Site) (off : Nat) (space : off + source.size ≤ (actionBytes s).size)
    (src : Discv5.Copy.X86_64.source (copyCall s v (sitePC s.rip i)) = source)
    (dest : Discv5.Copy.X86_64.destination (copyCall s v (sitePC s.rip i)) =
      ⟨(actionBytes s).base + BitVec.ofNat 64 off, source.size⟩)
    (live : v.ms = none) (direction : v.flags.df = false) (known : AuthorityFrame s v.mem) :
    Discv5.Copy.X86_64.Entry (copyGrants g) (copyCall s v (sitePC s.rip i)) := by
  let c := copyCall s v (sitePC s.rip i)
  have frame := call_frame entry (sitePC s.rip i) known
  have ret := call_continuation s v (sitePC s.rip i)
  have span : ∀ a, (Discv5.Copy.X86_64.destination c).Contains a → (actionBytes s).Contains a := by
    rw [show Discv5.Copy.X86_64.destination c = _ from dest]
    exact region_subset (group_span (action_valid entry fits) space)
  have sourceMember : source ∈ readRegions s := by
    simpa [readRegions] using (show source ∈ [endpoint s, lengthWord s, input s, returnSlot s] ++
      Discv5.Action.X86_64.scratchLoan s :: imageRegions s from List.mem_append_left _ member)
  have rsp : c.regs.rsp.toNat = s.regs.rsp.toNat - 64 := spill_nat entry (by decide : 8 ≤ 8)
  have start := entry.stackLower
  have upper := s.regs.rsp.isLt
  have returnIn : (callerCode s).Contains (sitePC s.rip i) :=
    offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) ((by decide +kernel : ∀ i : Site, offsets[i]! < 110) i)
  have copyLoc : (copyPC s.rip).toNat = s.rip.toNat - 6592 := BitVec.toNat_sub_of_le entry.codeBelow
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
    sourceValid := src.symm ▸ entry.readValid source member
    destinationValid := ?_
    stackValid := by change c.regs.rsp.toNat + 8 ≤ 2^64; rw [rsp]; omega
    separate := ?_
    separateCode := ?_
    separateStack := ?_
    stackAligned := by rw [rsp]; have := entry.stackAligned; omega
    canonicalReturn := by rw [ret]; exact site_canonical entry i
    externalReturn := ?_
    returnExecutable := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ returnIn).1
    codeGrant := fun a h => (entry.codeGrant (copyCode s) (by simp [imageRegions]) a h).1
    sourceGrant := fun a h => (entry.readGrant source (List.mem_append_left _ member) a (src ▸ h)).1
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
    change (actionBytes s).base.toNat + (actionBytes s).size ≤ 2^64 at valid
    change ((actionBytes s).base + BitVec.ofNat 64 off).toNat + source.size ≤ 2^64
    by_cases empty : source.size = 0
    · rw [empty, Nat.add_zero]
      exact Nat.le_of_lt (BitVec.isLt _)
    · have a : off < 2^64 := by omega
      have b : (actionBytes s).base.toNat + off < 2^64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
      omega
  · intro a inputHere outputHere
    exact entry.bufferApart source sourceMember a (src ▸ inputHere)
      (action_in_loan entry fits a (span a outputHere))
  · intro a codeHere outputHere
    exact entry.bufferApart (copyCode s) (by simp [readRegions, imageRegions]) a codeHere
      (action_in_loan entry fits a (span a outputHere))
  · intro a slotHere outputHere
    exact (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a
      (action_in_loan entry fits a (span a outputHere)) (slot a slotHere)
  · rw [ret]
    intro h
    change (copyPC s.rip).toNat ≤ (sitePC s.rip i).toNat ∧
      (sitePC s.rip i).toNat < (copyPC s.rip).toNat + 9 at h
    have below := entry.codeBelow
    have afterBody := returnIn.1
    change s.rip.toNat ≤ (sitePC s.rip i).toNat at afterBody
    omega

theorem endpoint_copy_source {s v : Cpu} (r : v.regs.rbx = s.regs.rsi) :
    Discv5.Copy.X86_64.source (endpointEntryState s v) = endpoint s := by
  change Region.mk v.regs.rbx 32 = Region.mk s.regs.rsi 32
  rw [r]

theorem endpoint_copy_destination {s v : Cpu} (out : v.regs.rax = (actionBytes s).base) :
    Discv5.Copy.X86_64.destination (endpointEntryState s v) = ⟨(actionBytes s).base + 16#64, 32⟩ := by
  change Region.mk (v.regs.rax + 16#64) 32 = _
  rw [out]

theorem packet_copy_source {s v : Cpu} (base : v.regs.rbp = packetBase s)
    (len : v.regs.r12 = s.mem.readSize .q (lengthField s)) :
    Discv5.Copy.X86_64.source (packetEntryState s v) = input s := by
  change Region.mk (v.regs.rbp + 24#64) v.regs.r12.toNat = _
  rw [base, len]
  rfl

theorem packet_copy_destination {s v : Cpu} (out : v.regs.r13 = (actionBytes s).base)
    (len : v.regs.r12 = s.mem.readSize .q (lengthField s)) :
    Discv5.Copy.X86_64.destination (packetEntryState s v) =
      ⟨(actionBytes s).base + 56#64, packetLength s⟩ := by
  change Region.mk (v.regs.r13 + 56#64) v.regs.r12.toNat = _
  rw [out, len]
  rfl

theorem endpoint_copy_entry {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.rax = (actionBytes s).base) (r : v.regs.rbx = s.regs.rsi)
    (live : v.ms = none) (df : v.flags.df = false) (frame : AuthorityFrame s v.mem) :
    Discv5.Copy.X86_64.Entry (copyGrants g) (endpointEntryState s v) := by
  have extent : 16 + (endpoint s).size ≤ (actionBytes s).size := by
    change 16 + 32 ≤ length (packetLength s)
    have h := (packet_length_bounds (packetLength s)).1
    omega
  exact copy_entry (v := endpointArgs s v) entry fits (endpoint s) (by simp) 22 16 extent
    (endpoint_copy_source r) (endpoint_copy_destination out) live df frame

theorem packet_copy_entry {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r13 = (actionBytes s).base) (base : v.regs.rbp = packetBase s)
    (len : v.regs.r12 = s.mem.readSize .q (lengthField s))
    (live : v.ms = none) (df : v.flags.df = false) (frame : AuthorityFrame s v.mem) :
    Discv5.Copy.X86_64.Entry (copyGrants g) (packetEntryState s v) := by
  exact copy_entry (v := packetArgs s v) entry fits (input s) (by simp) 27 56
    (packet_length_bounds (packetLength s)).1 (packet_copy_source base len)
    (packet_copy_destination out len) live df (payload_frame entry fits frame out)

theorem keeps_call_byte {s v w : Cpu} {resume : Address}
    (a : Address)
    (preserved : ∀ a, ¬(Discv5.Copy.X86_64.destination (copyCall s v resume)).Contains a →
      w.mem.read a = (copyCall s v resume).mem.read a)
    (outside : ¬(Discv5.Copy.X86_64.destination (copyCall s v resume)).Contains a)
    (outsideSlot : ∀ i < 8, spillAddress s 8 + BitVec.ofNat 64 i ≠ a) :
    w.mem.read a = v.mem.read a := by
  rw [preserved a outside]
  change (v.mem.writeSize .q (spillAddress s 8) resume).read a = _
  exact writeN_outside _ _ _ _ 8 (fun i hi eq => outsideSlot i hi eq.symm)

theorem call_slot_outside {g : Grants} {actual : Nat} {s : Cpu}
    (entry : Entry g actual s) {a : Address} (away : ¬(stack s).Contains a) :
    ∀ i < 8, spillAddress s 8 + BitVec.ofNat 64 i ≠ a := by
  intro i hi eq
  exact away (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)

theorem endpoint_copy_span {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.rax = (actionBytes s).base) :
    ∀ a, (Discv5.Copy.X86_64.destination (endpointEntryState s v)).Contains a → (actionBytes s).Contains a := by
  rw [endpoint_copy_destination out]
  exact region_subset (group_span (action_valid entry fits) (off := 16) (n := 32) (by
    have h := (packet_length_bounds (packetLength s)).1
    change 16 + 32 ≤ length (packetLength s)
    omega))

theorem packet_copy_span {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r13 = (actionBytes s).base)
    (len : v.regs.r12 = s.mem.readSize .q (lengthField s)) :
    ∀ a, (Discv5.Copy.X86_64.destination (packetEntryState s v)).Contains a → (actionBytes s).Contains a := by
  rw [packet_copy_destination out len]
  exact region_subset (group_span (action_valid entry fits) (off := 56)
    (n := packetLength s) (packet_length_bounds (packetLength s)).1)

end Discv5.SendPacket.X86_64
