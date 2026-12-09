import Proofs.Discv5CandidateInsertX86_64CopyLift

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def lastSlot (s : Cpu) : Nat := min (count s) (capacity - 1)

structure ShiftReady (initial s : Cpu) (index : Nat) : Prop where
  cursor : Cursor initial 40 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  shiftReg : s.regs.r13 = BitVec.ofNat 64 (lastSlot initial)
  indexReg : s.regs.r12 = BitVec.ofNat 64 index

theorem shiftLimitCompare (s : Cpu) (live : s.ms = none) :
    Effect s (retire 37 s) s.regs (s.rip + 4#64) ∧
      (retire 37 s).flags.cf = s.regs.r13.ult 16#64 := by
  change Effect s (step ⟨.bin .cmp .q (.reg .r13) (.imm 16), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .r13) (.imm 16), 4⟩ s).flags.cf = _
  rw [step_cmp_reg_imm .q .r13 16 live]
  constructor
  · constructor <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, ambient, Discv5.CandidateFind.X86_64.ambient] <;> rfl
  · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.subCF, Regs.get, Value.uval, BitVec.ult]

def shiftSetupTrace (s : Cpu) : List Access := [event s.rip 37, event s.rip 38] ++
  if count s < capacity then [] else [event s.rip 39]

theorem shiftSetup {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (start : ScanState initial s 37 index) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftSetupTrace initial) t ∧ ShiftReady initial t index := by
  let u := retire 37 s
  have effect := shiftLimitCompare s start.cursor.live
  have dst : s.rip + 4#64 = sitePC initial.rip 38 := start.cursor.pc ▸ site_add _ 37 38 4 (by decide)
  have obs : observe s (instructionAt 37) = event initial.rip 37 := by
    change (⟨s.rip, 4, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) start.cursor.pc
  have p37 := effect.1.atSite entry start.cursor rfl dst obs
  have cmp : u.flags.cf = decide (count initial < capacity) := by
    rw [effect.2, start.countReg]
    simp [BitVec.ult, count, countAddress, capacity, Discv5.Reference.CandidateFind.capacity]
  by_cases less : count initial < capacity
  · have p38 := p37.2.branchAt (j := 40) entry .b 6 true rfl (by change u.flags.cf = _; simp [cmp, less]) (by decide)
    refine ⟨_, ?_, p38.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [shiftSetupTrace, less] using p37.1.append p38.1
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · change u.regs.r13 = _
      rw [effect.1.regs, start.countReg]
      have cap : count initial ≤ capacity - 1 := by omega
      rw [lastSlot, Nat.min_eq_left cap]
      simp only [count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact effect.1.regs.symm ▸ start.indexReg
  · have p38 := p37.2.branchAt (j := 39) entry .b 6 false rfl (by change u.flags.cf = _; simp [cmp, less]) (by decide)
    have p39 := p38.2.immAt (j := 40) entry .r13 15 6 rfl (by decide)
    refine ⟨_, ?_, p39.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [shiftSetupTrace, less] using p37.1.append (p38.1.append p39.1)
    · change u.regs.rsp = _
      exact effect.1.regs.symm ▸ start.stackPtr
    · change u.regs.r15 = _
      exact effect.1.regs.symm ▸ start.scratchReg
    · change u.regs.rbx = _
      exact effect.1.regs.symm ▸ start.lookupReg
    · change u.regs.rbp = _
      exact effect.1.regs.symm ▸ start.nodeReg
    · change Value.trunc .d 15 = _
      have eq : count initial = capacity := Nat.le_antisymm entry.countLimit (by omega)
      simp [lastSlot, eq, capacity, Discv5.Reference.CandidateFind.capacity, Value.trunc, Size.mask]
    · change u.regs.r12 = _
      exact effect.1.regs.symm ▸ start.indexReg

theorem shiftCompare (s : Cpu) (live : s.ms = none) :
    Effect s (retire 40 s) s.regs (s.rip + 3#64) ∧
      (retire 40 s).flags.cf = s.regs.r13.ult s.regs.r12 ∧
      (retire 40 s).flags.zf = (s.regs.r13 == s.regs.r12) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ s).flags.cf = _ ∧
    (step ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ s).flags.zf = _
  rw [step_cmp_reg_reg .q .r13 .r12 live]
  constructor
  · constructor <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, ambient, Discv5.CandidateFind.X86_64.ambient] <;> rfl
  · constructor
    · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.subCF, Regs.get, Value.uval, BitVec.ult]
    · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.fromResult, Flags.subResult, Regs.get, Value.isZero]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h
        have eq := congrArg (fun v : Val => v + s.regs.r12) h
        simpa [BitVec.sub_add_cancel] using eq
      · intro h
        rw [h, BitVec.sub_self]

def shiftCheckTrace (s : Cpu) : List Access := [event s.rip 40, event s.rip 41]

theorem shiftCheck {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (start : ShiftReady initial s index) (inside : index < capacity) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftCheckTrace initial) t ∧
      Cursor initial (if lastSlot initial ≤ index then 49 else 42) t ∧
      t.regs = s.regs := by
  let u := retire 40 s
  have effect := shiftCompare s start.cursor.live
  have dst : s.rip + 3#64 = sitePC initial.rip 41 := start.cursor.pc ▸ site_add _ 40 41 3 (by decide)
  have obs : observe s (instructionAt 40) = event initial.rip 40 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p40 := effect.1.atSite entry start.cursor rfl dst obs
  have bound : lastSlot initial < capacity := by
    unfold lastSlot
    have lim := Nat.min_le_right (count initial) (capacity - 1)
    unfold capacity Discv5.Reference.CandidateFind.capacity at *
    omega
  have test : (u.flags.cf || u.flags.zf) = decide (lastSlot initial ≤ index) := by
    rw [effect.2.1, effect.2.2, start.shiftReg, start.indexReg]
    have a : lastSlot initial < 2^64 := by unfold capacity Discv5.Reference.CandidateFind.capacity at bound; omega
    have b : index < 2^64 := by unfold capacity Discv5.Reference.CandidateFind.capacity at inside; omega
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b,
      ← BitVec.toNat_inj]
    have equal : (BitVec.ofNat 64 (lastSlot initial) == BitVec.ofNat 64 index) =
        decide (lastSlot initial = index) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
    rw [equal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  by_cases done : lastSlot initial ≤ index
  · have p41 := p40.2.branchAt (j := 49) entry .be 28 true rfl (by change (u.flags.cf || u.flags.zf) = _; simp [test, done]) (by decide)
    refine ⟨_, p40.1.append p41.1, ?_, effect.1.regs⟩
    simpa [done] using p41.2
  · have p41 := p40.2.branchAt (j := 42) entry .be 28 false rfl (by change (u.flags.cf || u.flags.zf) = _; simp [test, done]) (by decide)
    refine ⟨_, p40.1.append p41.1, ?_, effect.1.regs⟩
    simpa [done] using p41.2

end Discv5.CandidateInsert.X86_64
