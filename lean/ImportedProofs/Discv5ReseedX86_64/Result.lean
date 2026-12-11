import ImportedProofs.Discv5ReseedX86_64.Spec
import ImportedProofs.Discv5ReseedX86_64.Restore
import ImportedProofs.Discv5ReseedX86_64.Fetch

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxHeartbeats 1800000

attribute [local irreducible] child Mem.readSize Mem.writeSize

theorem child_result_regs (base destination : Val) (s out : Cpu) (running : s.ms = none)
    (result : CallResult (child base destination s) out (message s)) :
    out.ms = none ∧ out.rip = base + 132#64 ∧ out.regs.get .rsp = locals s := by
  obtain ⟨_, _, stack, _, _⟩ := child_regs base destination s running
  refine ⟨result.live, ?_, ?_⟩
  · rw [result.pc, stack, child_return]
  · rw [result.stack, stack]
    apply BitVec.sub_add_cancel

theorem child_result_frame (base destination : Val) (s out : Cpu) (running : s.ms = none)
    (result : CallResult (child base destination s) out (message s)) :
    PreservedOutside (child base destination s).mem.read out.mem.read
      (keyRegion s) ⟨(privateStack s).base, 512⟩ := by
  obtain ⟨_, _, _, _, output⟩ := child_regs base destination s running
  simpa only [stackRegion, child_frameBase _ _ _ running, outputRegion, output, keyRegion] using result.frame

theorem result_spill (base destination : Val) (branch : UInt32) (s out : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority)
    (result : CallResult (child base destination s) out (message s))
    (offset : Nat) (bound : offset + 8 ≤ 152) :
    out.mem.readSize .q (locals s + BitVec.ofNat 64 offset) = readWord s offset := by
  have geo := geometry s entry.stackBelow
  have ownNat := own_base_nat s entry.stackBelow
  have localNat := local_base_nat s entry.stackBelow
  have stable : ∀ j < 8, out.mem.read (locals s + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) =
      (child base destination s).mem.read (locals s + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have localMem : (Region.mk (locals s) 152).Contains (locals s + BitVec.ofNat 64 (offset+j)) :=
      caller_region_contains_offset _ geo.localValid _ (by change offset + j < 152; omega)
    have onStack : (privateStack s).Contains (locals s + BitVec.ofNat 64 (offset+j)) :=
      geo.localInside.contained _ localMem
    apply child_result_frame _ _ _ _ entry.live result
    · exact fun h => entry.stackKey _ ⟨onStack, h⟩
    · intro h
      change (locals s).toNat ≤ (locals s + BitVec.ofNat 64 (offset+j)).toNat ∧ _ at localMem
      change _ ∧ (locals s + BitVec.ofNat 64 (offset+j)).toNat < (privateStack s).base.toNat + 512 at h
      have sp := entry.stackBelow
      omega
  exact (read_word_congr _ _ _ stable).trans (child_input_word _ _ _ _ bound)

theorem result_outer_return (base destination : Val) (branch : UInt32) (s out : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority)
    (result : CallResult (child base destination s) out (message s)) :
    out.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  have smooth := child_result_frame _ _ _ _ entry.live result
  have geo := geometry s entry.stackBelow
  have ownNat := own_base_nat s entry.stackBelow
  apply read_word_congr
  intro j bound
  let p := s.regs.get .rsp + BitVec.ofNat 64 j
  have retSlot : (originalReturn s).Contains p :=
    caller_region_contains_offset _ entry.originalReturnValid j bound
  have ownOutside : ¬(privateStack s).Contains p := by
    intro h
    change (s.regs.get .rsp).toNat ≤ p.toNat ∧ _ at retSlot
    change _ ∧ p.toNat < (privateStack s).base.toNat + 664 at h
    have sp := entry.stackBelow
    omega
  exact (smooth p (fun h => entry.keyReturn p ⟨h,retSlot⟩)
    (fun h => ownOutside (geo.callStackInside.contained p h))).trans
      (child_mem_outside base destination s entry.stackBelow p ownOutside)

theorem result_original_frame (base destination : Val) (branch : UInt32) (s out : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority)
    (result : CallResult (child base destination s) out (message s)) :
    PreservedOutside s.mem.read out.mem.read (keyRegion s) (privateStack s) := by
  have rules := child_result_frame _ _ _ _ entry.live result
  have geo := geometry s entry.stackBelow
  intro p key stack
  exact (rules p key (fun h => stack (geo.callStackInside.contained p h))).trans
    (child_mem_outside base destination s entry.stackBelow p stack)

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (memoryBytes32)

theorem wrapper_result (base destination : Val) (branch : UInt32) (s out : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority)
    (result : CallResult (child base destination s) out (message s)) : Result s (restore out) := by
  obtain ⟨live, pc, stack⟩ := child_result_regs _ _ _ _ entry.live result
  have origSp : locals s + 152#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  have retWord := result_outer_return _ _ _ _ _ _ entry result
  have retCanonical : canonical (out.mem.readSize .q (out.regs.get .rsp + 152#64)) = true := by
    rw [stack, origSp, retWord]
    exact entry.returnCanonical
  obtain ⟨running, mem, ended, finalSP, b, bp, a12, a13, a14, a15⟩ :=
    restore_regs out live retCanonical
  have stable := result_spill _ _ _ _ _ _ entry result
  have source := source_outside _ _ _ _ _ entry
  obtain ⟨_, _, _, _, output⟩ := child_regs base destination s entry.live
  refine ⟨running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [ended, stack, origSp]
  · rw [finalSP, stack]
    have association : locals s + 160#64 = locals s + 152#64 + 8#64 :=
      (BitVec.add_assoc (locals s) 152#64 8#64).symm
    rw [association]
    rw [origSp]
  · rw [b, stack]
    exact (stable 144 (by decide)).trans ((writtenWord s source 144 (by decide) (by decide)).trans rfl)
  · rw [bp, stack]
    exact (stable 136 (by decide)).trans ((writtenWord s source 136 (by decide) (by decide)).trans rfl)
  · rw [a12, stack]
    exact (stable 128 (by decide)).trans ((writtenWord s source 128 (by decide) (by decide)).trans rfl)
  · rw [a13, stack]
    exact (stable 120 (by decide)).trans ((writtenWord s source 120 (by decide) (by decide)).trans rfl)
  · rw [a14, stack]
    exact (stable 112 (by decide)).trans ((writtenWord s source 112 (by decide) (by decide)).trans rfl)
  · rw [a15, stack]
    exact (stable 104 (by decide)).trans ((writtenWord s source 104 (by decide) (by decide)).trans rfl)
  · rw [mem]
    simpa only [output] using result.digest
  · rw [mem]
    exact result_original_frame _ _ _ _ _ _ entry result

theorem serial_result (base destination : Val) (branch : UInt32) (s : Cpu) (authority : Authority)
    (entry : Entry base destination branch s authority) :
    ∃ out events, NativeSerial destination (child base destination s) out (message s) 88 authority events ∧
      Result s (restore out) := by
  obtain ⟨out, events, ran⟩ := child_serial base destination branch s authority entry
  exact ⟨out, events, ran, wrapper_result base destination branch s out authority entry ran.result⟩

end Discv5.Reseed.X86_64
