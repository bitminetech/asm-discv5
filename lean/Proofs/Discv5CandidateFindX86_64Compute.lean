import Proofs.Discv5CandidateFindX86_64Step

namespace Discv5.CandidateFind.X86_64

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
    Flags.subCF, Value.uval, and_full, ambient, relative, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.readMem, imulr_q, Flags.mulFlags, Value.isZero])

theorem zeroIndex (s : Cpu) (live : s.ms = none) :
    Effect s (retire 9 s) {s.regs with r12 := 0} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem compareCount (s : Cpu) (live : s.ms = none) :
    Effect s (retire 10 s) s.regs (s.rip + 4) ∧
      (retire 10 s).flags.cf = s.regs.r12.ult (s.mem.readSize .q (s.regs.rbx + 48)) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .r12) (.mem (relative .rbx 48)), 4⟩ s) _ _ ∧
      (step ⟨.bin .cmp .q (.reg .r12) (.mem (relative .rbx 48)), 4⟩ s).flags.cf = _
  refine ⟨?_, ?_⟩
  · constructor <;> simp_compute live <;> rfl
  · simp_compute live
    rfl

theorem scaleIndex (s : Cpu) (live : s.ms = none) :
    Effect s (retire 12 s) {s.regs with r13 := (Value.imulPair .q s.regs.r12 112).1} (s.rip + 4) := by
  change Effect s (step ⟨.imulr .q .r13 (.reg .r12) (some 112), 4⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem addressIndex (s : Cpu) (live : s.ms = none) :
    Effect s (retire 13 s) {s.regs with r13 := s.regs.rbx + s.regs.r13 + 56} (s.rip + 5) := by
  change Effect s (step ⟨.lea .q .r13 {base := some .rbx, index := some .r13, disp := 56}, 5⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem checkResult (s : Cpu) (live : s.ms = none) :
    Effect s (retire 18 s) s.regs (s.rip + 3) ∧
      (retire 18 s).flags.zf = (s.regs.rax == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s) _ _ ∧
      (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s).flags.zf = _
  refine ⟨?_, ?_⟩
  · constructor <;> simp_compute live <;> rfl
  · simp_compute live

theorem nextIndex (s : Cpu) (live : s.ms = none) :
    Effect s (retire 20 s) {s.regs with r12 := s.regs.r12 + 1} (s.rip + 3) := by
  change Effect s (step ⟨.un .inc .q (.reg .r12), 3⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem zeroResult (s : Cpu) (live : s.ms = none) :
    Effect s (retire 24 s) {s.regs with rax := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem product (i : Nat) (inside : i < capacity) :
    (Value.imulPair .q (BitVec.ofNat 64 i) 112#64).1 = BitVec.ofNat 64 (i * 112) := by
  have exactFinite : ∀ v : Fin 16,
      (Value.imulPair .q (BitVec.ofNat 64 v.val) 112#64).1 = BitVec.ofNat 64 (v.val * 112) := by
    decide +kernel
  exact exactFinite ⟨i, inside⟩

theorem Effect.atSite {a : Authority} {initial s t : Cpu} {i j : Site} {r : Regs} {p : Address}
    (entry : Entry a initial) (start : Cursor initial i s) (e : Effect s t r p)
    (native : retire i s = t) (to : p = sitePC initial.rip j)
    (observation : observe s (instructionAt i) = observed) :
    Replay initial.rip (continuation initial) s [observed] t ∧ Cursor initial j t :=
  start.scalar entry native (e.pc.trans to) e.mem e.ambientEq observation

end Discv5.CandidateFind.X86_64
