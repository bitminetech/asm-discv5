import Proofs.Discv5CandidateInsertX86_64ScanStart

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem scanCompare (s : Cpu) (live : s.ms = none) :
    Effect s (retire 24 s) s.regs (s.rip + 3#64) ∧
      (retire 24 s).flags.cf = s.regs.r12.ult s.regs.r13 := by
  change Effect s (step ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩ s).flags.cf = _
  rw [step_cmp_reg_reg .q .r12 .r13 live]
  constructor
  · constructor <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, ambient, Discv5.CandidateFind.X86_64.ambient] <;> rfl
  · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.subCF, Regs.get, Value.uval, BitVec.ult]

def scanGuardTrace (s : Cpu) : List Access := [event s.rip 24, event s.rip 25]

theorem scanGuard {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index : Nat}
    (start : ScanState initial s 24 index) (within : index ≤ count initial) :
    ∃ t, Replay initial.rip (continuation initial) s (scanGuardTrace initial) t ∧
      ScanState initial t (if index < count initial then 26 else 35) index := by
  let u := retire 24 s
  have effect := scanCompare s start.cursor.live
  have dst : s.rip + 3#64 = sitePC initial.rip 25 := start.cursor.pc ▸ site_add _ 24 25 3 (by decide)
  have obs : observe s (instructionAt 24) = event initial.rip 24 := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.cursor.pc
  have p24 := effect.1.atSite entry start.cursor rfl dst obs
  have small : index < 2^64 := by have lim := entry.countLimit; unfold capacity Discv5.Reference.CandidateFind.capacity at lim; omega
  have cmp : u.flags.cf = decide (index < count initial) := by
    rw [effect.2, start.indexReg, start.countReg]
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, count, countAddress]
  by_cases less : index < count initial
  · have p25 := p24.2.branchAt (j := 26) entry .ae 30 false rfl (by change (!u.flags.cf) = _; simp [cmp, less]) (by decide)
    refine ⟨_, p24.1.append p25.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [less] using p25.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · exact effect.1.regs.symm ▸ start.countReg
    · exact effect.1.regs.symm ▸ start.indexReg
  · have p25 := p24.2.branchAt (j := 35) entry .ae 30 true rfl (by change (!u.flags.cf) = _; simp [cmp, less]) (by decide)
    refine ⟨_, p24.1.append p25.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [less] using p25.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · exact effect.1.regs.symm ▸ start.countReg
    · exact effect.1.regs.symm ▸ start.indexReg

end Discv5.CandidateInsert.X86_64
