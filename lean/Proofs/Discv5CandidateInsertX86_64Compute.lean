import Proofs.Discv5CandidateInsertX86_64Step

namespace Discv5.CandidateInsert.X86_64

open X86 Discv5.Baseline
open Discv5.Reference.CandidateFind

set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

abbrev retire (i : Site) (s : Cpu) := step (instructionAt i) s

structure Effect (s t : Cpu) (r : Regs) (p : Address) : Prop where
  regs : t.regs = r
  pc : t.rip = p
  mem : t.mem = s.mem
  ambientEq : ambient t = ambient s

private theorem and_full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

private theorem imulr_q : imulrEncodable .q = true := by decide
local macro "simp_compute" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, Flags.sub,
    Flags.subCF, Value.uval, and_full, ambient, Discv5.CandidateFind.X86_64.ambient, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.readMem, imulr_q, Flags.mulFlags, Value.isZero])

theorem checkResult (s : Cpu) (live : s.ms = none) :
    Effect s (retire 15 s) s.regs (s.rip + 3) ∧
      (retire 15 s).flags.zf = (s.regs.rax == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s) _ _ ∧
      (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s).flags.zf = _
  refine ⟨?_, ?_⟩
  · constructor <;> simp_compute live <;> rfl
  · simp_compute live

theorem zeroResult (s : Cpu) (live : s.ms = none) :
    Effect s (retire 64 s) {s.regs with rax := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem Effect.atSite {a : Authority} {initial s t : Cpu} {i j : Site} {r : Regs} {p : Address}
    (entry : Entry a initial) (start : Cursor initial i s) (e : Effect s t r p)
    (native : retire i s = t) (to : p = sitePC initial.rip j)
    (observation : observe s (instructionAt i) = observed) :
    Replay initial.rip (continuation initial) s [observed] t ∧ Cursor initial j t :=
  start.scalar entry native (e.pc.trans to) e.mem e.ambientEq observation

end Discv5.CandidateInsert.X86_64
