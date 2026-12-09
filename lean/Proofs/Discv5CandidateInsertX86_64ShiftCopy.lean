import Proofs.Discv5CandidateInsertX86_64CopyChecked

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

theorem shift_copy_target (base : Address) : sitePC base 47 + 5#64 + (-11428#64) = copyPC base := by
  change base + 159#64 + 5#64 + (-11428#64) = base - 11264#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem shiftCopyArgs {a : Authority} {initial s : Cpu} {index next : Nat} (entry : Entry a initial)
    (ready : ShiftCall initial s index next) (positive : 0 < next) (bound : next < capacity) :
    CopyArgs a initial s 47 48 (slot initial (next - 1)) (slot initial next) 112 := by
  have previous : next - 1 < capacity := by omega
  refine ⟨ready.cursor, ready.stackPtr, ready.source, ready.destination, ready.width, by decide,
    slotExtentValid entry previous (by decide), slotExtentValid entry bound (by decide),
    slotsDisjoint entry previous bound (by omega), ?_, ?_⟩
  · intro p hp
    have table := slotExtentTable entry previous (by decide : 112 ≤ 112) hp
    exact (entry.readable (lookupLoan initial) (by simp) p (table_in_lookup entry table)).1
  · intro p hp
    exact slotExtentTable entry bound (by decide : 112 ≤ 112) hp

theorem shiftCopyResume (initial : Cpu) : sitePC initial.rip 47 + 5#64 = copyResume initial 48 := by
  change initial.rip + 159#64 + 5#64 = initial.rip + 164#64
  rw [BitVec.add_assoc]
  rfl

structure ShiftReturned (initial s : Cpu) (index next : Nat) : Prop where
  cursor : MutableCursor initial 48 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  shiftReg : s.regs.r13 = BitVec.ofNat 64 (next - 1)
  indexReg : s.regs.r12 = BitVec.ofNat 64 index

theorem shiftCopy {a : Authority} {initial s : Cpu} {index next : Nat} (entry : Entry a initial)
    (ready : ShiftCall initial s index next) (positive : 0 < next) (bound : next < capacity) :
    ∃ t trace,
      NativeTrace initial.rip (continuation initial) s trace t ∧
      ShiftReturned initial t index next ∧
      Discv5.Copy.X86_64.readBytes t.mem (slot initial next) 112 =
        Discv5.Copy.X86_64.readBytes (enteredCopy initial s 48).mem (slot initial (next - 1)) 112 ∧
      (∀ p, ¬(⟨slot initial next, 112⟩ : Region).Contains p →
        t.mem.read p = (enteredCopy initial s 48).mem.read p) ∧
      trace.length = 117 ∧ ∃ events,
        trace = [⟨sitePC initial.rip 47, 5, none, some (spillAddress initial 8, 8)⟩] ++ events.map copyAccess ∧
        Discv5.Copy.X86_64.Completed (enteredCopy initial s 48) t events := by
  let args := shiftCopyArgs entry ready positive bound
  have op : instructionAt 47 = ⟨.call (.rel (-11428#64)), 5⟩ := by decide +kernel
  have target := shift_copy_target initial.rip
  have resume := shiftCopyResume initial
  obtain ⟨first, frame, _, _⟩ := enter_copy entry args (-11428#64) op target resume
  obtain ⟨t, events, complete, native, concrete, atResume, stack, live, length⟩ :=
    checkedCopy entry args (-11428#64) op target resume
  have checked := checkedCopyEntry entry args (-11428#64) op target resume
  have result := X86_64.discv5_copy.equal.reference (copyGrants a) (enteredCopy initial s 48) t events checked complete
  have safety := X86_64.discv5_copy.equal.memorySafety (copyGrants a) (enteredCopy initial s 48) t events checked complete
  have frame' : MutableFrame initial t.mem := by
    apply frame.afterTable entry
    intro p outside
    apply safety.2
    intro inDestination
    apply outside
    apply args.destinationTable
    change (⟨s.regs.rdi, s.regs.rdx.toNat⟩ : Region).Contains p at inDestination
    rw [ready.destination, ready.width] at inDestination
    exact inDestination
  have stable : ambient t = ambient initial := by
    rw [concrete]
    exact ready.cursor.stable
  have values : Discv5.Copy.X86_64.readBytes t.mem (slot initial next) 112 =
      Discv5.Copy.X86_64.readBytes (enteredCopy initial s 48).mem (slot initial (next - 1)) 112 := by
    obtain ⟨bytes, _⟩ := result
    change Discv5.Copy.X86_64.readBytes t.mem s.regs.rdi s.regs.rdx.toNat =
      Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (enteredCopy initial s 48).mem s.regs.rsi s.regs.rdx.toNat) at bytes
    simpa [ready.destination, ready.source, ready.width, Discv5.Copy.reference] using bytes
  have saved15 : t.regs.r15 = scratch initial := by rw [concrete]; exact ready.scratchReg
  have savedbx : t.regs.rbx = lookup initial := by rw [concrete]; exact ready.lookupReg
  have savedbp : t.regs.rbp = node initial := by rw [concrete]; exact ready.nodeReg
  have saved13 : t.regs.r13 = BitVec.ofNat 64 (next - 1) := by rw [concrete]; exact ready.shiftReg
  have saved12 : t.regs.r12 = BitVec.ofNat 64 index := by rw [concrete]; exact ready.indexReg
  have outside : ∀ p, ¬(⟨slot initial next, 112⟩ : Region).Contains p →
      t.mem.read p = (enteredCopy initial s 48).mem.read p := by
    intro p hp
    apply safety.2
    change ¬(⟨s.regs.rdi, s.regs.rdx.toNat⟩ : Region).Contains p
    simpa [ready.destination, ready.width] using hp
  refine ⟨t, _, (NativeTrace.ofReplay first).append native,
    ⟨⟨atResume, live, frame', stable⟩, stack, saved15, savedbx, savedbp, saved13, saved12⟩, values, outside, ?_, events, rfl, complete⟩
  simp [length]

end Discv5.CandidateInsert.X86_64
