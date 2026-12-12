import ImportedProofs.Discv5ChallengeNew.X86_64.Fields

namespace Discv5.ChallengeNew.X86_64

open X86

def testFound : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def noRecord : Instr := ⟨.jcc .e 4, 2⟩
def loadSequence : Instr := loadWord .rax .rax 112

theorem lookup_decodes :
    [183, 186, 188].map fetchAt = [some testFound, some noRecord, some loadSequence] := by
  decide +kernel

def lookupSequence (s : Cpu) : Cpu :=
  let t := step testFound s
  let u := step noRecord t
  if s.regs.get .rax = 0#64 then u else step loadSequence u

attribute [local irreducible] Mem.readSize

theorem step_testFound (s : Cpu) (live : s.ms = none) :
    step testFound s = {s.undefBit.2 with flags := Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags, rip := s.rip + 3#64} := by
  simp [testFound, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q, BitVec.and_self]

theorem test_found_value (x : Val) (bit : Bool) (flags : Flags) :
    Cc.e.eval (Flags.logic .q x bit flags) = decide (x = 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]

theorem lookup_arguments (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 9#64) = true) :
    let t := lookupSequence s
    t.rip = s.rip + 9#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .rax = (if s.regs.get .rax = 0#64 then 0#64 else s.mem.readSize .q (s.regs.get .rax + 112#64)) := by
  unfold lookupSequence
  rw [step_testFound _ live, noRecord]
  dsimp only
  rw [step_jcc]
  · dsimp only
    rw [test_found_value]
    by_cases h : s.regs.get .rax = 0#64
    · simp [h, BitVec.add_assoc, live, Cpu.undefBit]
    · simp [h, loadSequence, step_loadWord, BitVec.add_assoc, live, Regs.get_set_ne, Cpu.undefBit]
  · simpa [Cpu.undefBit] using live
  · intro _
    change canonical (s.rip + 3#64 + 2#64 + 4#64) = true
    simpa only [BitVec.add_assoc] using target

end Discv5.ChallengeNew.X86_64
