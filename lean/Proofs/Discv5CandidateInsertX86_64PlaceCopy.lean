import Proofs.Discv5CandidateInsertX86_64PlaceArguments

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

theorem place_copy_target (base : Address) : sitePC base 54 + 5#64 + (-11455#64) = copyPC base := by
  change base + 186#64 + 5#64 + (-11455#64) = base - 11264#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem placeCopyArgs {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (ready : PlaceCall initial s index) (bound : index < capacity) :
    CopyArgs a initial s 54 55 (node initial) (slot initial index) 104 := by
  refine ⟨ready.cursor, ready.stackPtr, ready.source, ready.destination, ready.width, by decide,
    entry.nodeValid, slotExtentValid entry bound (by decide), ?_, ?_, ?_⟩
  · intro p src dst
    exact (entry.writableSeparate (nodeLoan initial) (by simp)).2 p src
      (slotExtentTable entry bound (by decide : 104 ≤ 112) dst)
  · intro p hp
    exact (entry.readable (nodeLoan initial) (by simp) p hp).1
  · intro p hp
    exact slotExtentTable entry bound (by decide : 104 ≤ 112) hp

theorem placeCopyResume (initial : Cpu) : sitePC initial.rip 54 + 5#64 = copyResume initial 55 := by
  change initial.rip + 186#64 + 5#64 = initial.rip + 191#64
  rw [BitVec.add_assoc]
  rfl

structure PlaceReturned (initial s : Cpu) (index : Nat) : Prop where
  cursor : MutableCursor initial 55 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  indexReg : s.regs.r12 = BitVec.ofNat 64 index
  slotReg : s.regs.r14 = slot initial index

theorem placeCopy {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (ready : PlaceCall initial s index) (bound : index < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧ PlaceReturned initial t index ∧
      Discv5.Copy.X86_64.readBytes t.mem (slot initial index) 104 =
        Discv5.Copy.X86_64.readBytes s.mem (node initial) 104 ∧
      (∀ p, ¬(⟨slot initial index, 104⟩ : Region).Contains p →
        t.mem.read p = (enteredCopy initial s 55).mem.read p) ∧ trace.length = 109 ∧ ∃ events,
        trace = [⟨sitePC initial.rip 54, 5, none, some (spillAddress initial 8, 8)⟩] ++ events.map copyAccess ∧
        Discv5.Copy.X86_64.Completed (enteredCopy initial s 55) t events := by
  let args := placeCopyArgs entry ready bound
  have op : instructionAt 54 = ⟨.call (.rel (-11455#64)), 5⟩ := by decide +kernel
  have target := place_copy_target initial.rip
  have resume := placeCopyResume initial
  obtain ⟨first, frame, _, _⟩ := enter_copy entry args (-11455#64) op target resume
  obtain ⟨t, events, complete, native, concrete, atResume, stack, live, length⟩ :=
    checkedCopy entry args (-11455#64) op target resume
  have checked := checkedCopyEntry entry args (-11455#64) op target resume
  have result := X86_64.discv5_copy.equal.reference (copyGrants a) (enteredCopy initial s 55) t events checked complete
  have safety := X86_64.discv5_copy.equal.memorySafety (copyGrants a) (enteredCopy initial s 55) t events checked complete
  have frame' : MutableFrame initial t.mem := by
    apply frame.afterTable entry
    intro p outside
    apply safety.2
    intro hit
    apply outside
    apply args.destinationTable
    change (⟨s.regs.rdi, s.regs.rdx.toNat⟩ : Region).Contains p at hit
    rwa [ready.destination, ready.width] at hit
  have stable : ambient t = ambient initial := by rw [concrete]; exact ready.cursor.stable
  have sourceStable : Discv5.Copy.X86_64.readBytes (enteredCopy initial s 55).mem (node initial) 104 =
      Discv5.Copy.X86_64.readBytes s.mem (node initial) 104 := by
    apply readBytes_congr
    intro i hi
    apply enteredCopy_outside entry args
    intro stackHit
    exact (entry.writableSeparate (nodeLoan initial) (by simp)).1 _
      (Discv5.Bucket.X86_64.offset_in entry.nodeValid hi) stackHit
  have values : Discv5.Copy.X86_64.readBytes t.mem (slot initial index) 104 =
      Discv5.Copy.X86_64.readBytes s.mem (node initial) 104 := by
    obtain ⟨bytes, _⟩ := result
    change Discv5.Copy.X86_64.readBytes t.mem s.regs.rdi s.regs.rdx.toNat =
      Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (enteredCopy initial s 55).mem s.regs.rsi s.regs.rdx.toNat) at bytes
    simpa [ready.destination, ready.source, ready.width, Discv5.Copy.reference, sourceStable] using bytes
  have outside : ∀ p, ¬(⟨slot initial index, 104⟩ : Region).Contains p →
      t.mem.read p = (enteredCopy initial s 55).mem.read p := by
    intro p hp
    apply safety.2
    change ¬(⟨s.regs.rdi, s.regs.rdx.toNat⟩ : Region).Contains p
    simpa [ready.destination, ready.width] using hp
  refine ⟨t, _, (NativeTrace.ofReplay first).append native,
    ⟨⟨atResume, live, frame', stable⟩, stack, ?_, ?_, ?_, ?_, ?_⟩, values, outside, ?_, events, rfl, complete⟩
  · rw [concrete]; exact ready.scratchReg
  · rw [concrete]; exact ready.lookupReg
  · rw [concrete]; exact ready.nodeReg
  · rw [concrete]; exact ready.indexReg
  · rw [concrete]; exact ready.slotReg
  · simp [length]

end Discv5.CandidateInsert.X86_64
