import Proofs.Discv5CandidateInsertX86_64CopyGeometry

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false


structure MutableShiftReady (initial s : Cpu) (index next : Nat) : Prop where
  cursor : MutableCursor initial 40 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  shiftReg : s.regs.r13 = BitVec.ofNat 64 next
  indexReg : s.regs.r12 = BitVec.ofNat 64 index

theorem ShiftReady.mutable {initial s : Cpu} {index : Nat} (ready : ShiftReady initial s index) :
    MutableShiftReady initial s index (lastSlot initial) :=
  ⟨MutableCursor.ofCursor ready.cursor, ready.stackPtr, ready.scratchReg, ready.lookupReg, ready.nodeReg, ready.shiftReg, ready.indexReg⟩

theorem mutableShiftCheck {a : Authority} {initial s : Cpu} {index next : Nat} (entry : Entry a initial)
    (start : MutableShiftReady initial s index next) (inside : index < capacity) (bound : next < capacity) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftCheckTrace initial) t ∧
      MutableCursor initial (if next ≤ index then 49 else 42) t ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  let u := retire 40 s
  have effect := shiftCompare s start.cursor.live
  have dst : s.rip + 3#64 = sitePC initial.rip 41 := start.cursor.pc ▸ site_add _ 40 41 3 (by decide)
  have obs : observe s (instructionAt 40) = event initial.rip 40 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p40 := effect.1.atMutableSite entry start.cursor rfl dst obs
  have test : (u.flags.cf || u.flags.zf) = decide (next ≤ index) := by
    rw [effect.2.1, effect.2.2, start.shiftReg, start.indexReg]
    have a : next < 2^64 := by unfold capacity Discv5.Reference.CandidateFind.capacity at bound; omega
    have b : index < 2^64 := by unfold capacity Discv5.Reference.CandidateFind.capacity at inside; omega
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b,
      ← BitVec.toNat_inj]
    have equal : (BitVec.ofNat 64 (next) == BitVec.ofNat 64 index) =
        decide (next = index) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
    rw [equal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  by_cases done : next ≤ index
  · have p41 := p40.2.branchAt (j := 49) entry .be 28 true rfl (by change (u.flags.cf || u.flags.zf) = _; simp [test, done]) (by decide)
    refine ⟨_, p40.1.append p41.1, ?_, effect.1.regs, effect.1.mem⟩
    simpa [done] using p41.2
  · have p41 := p40.2.branchAt (j := 42) entry .be 28 false rfl (by change (u.flags.cf || u.flags.zf) = _; simp [test, done]) (by decide)
    refine ⟨_, p40.1.append p41.1, ?_, effect.1.regs, effect.1.mem⟩
    simpa [done] using p41.2

end Discv5.CandidateInsert.X86_64
