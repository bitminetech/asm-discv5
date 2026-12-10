import Proofs.Discv5SetEndpointX86_64LeafStack

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option Elab.async false

def interior : List Site := [7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48,50,51]

theorem wrapper_interior_member : ∀ j : Site, 7 ≤ j.val → j.val ≤ 51 → j.val ≠ 18 → j.val ≠ 30 → j.val ≠ 43 → j.val ≠ 49 → j ∈ interior := by
  decide +kernel


private theorem site_full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes

private def siteEA (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def siteMem (base : GPR) (disp : Address) : Operand := .mem (siteEA base disp)
private def siteRip (disp : Address) : Ea := {ripRel := true, disp}

private theorem wrapper_site_7 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (7 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rbx) (.reg .rdi)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_8 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (8 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rbp) (.reg .rsi)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_9 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (9 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .xor .d (.reg .r15) (.reg .r15)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_10 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (10 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rax) (siteMem .rbp 8)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_11 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (11 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .rax) (.imm 4)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_12 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (12 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ne 48),2⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_13 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (13 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_14 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (14 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rsi (siteRip (-3767))),7⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_15 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (15 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .rdx) (.imm 2)),5⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_16 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (16 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rcx (siteEA .rbp 16)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_17 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (17 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .r8) (.imm 4)),6⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_19 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (19 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_20 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (20 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .r12 (siteRip (-3793))),7⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_21 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (21 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .r13) (.imm 3)),6⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_22 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (22 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jmp (.rel 52)),2⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_23 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (23 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .rax) (.imm 6)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_24 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (24 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ne 111),2⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_25 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (25 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_26 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (26 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rsi (siteRip (-3813))),7⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_27 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (27 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .rdx) (.imm 3)),5⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_28 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (28 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rcx (siteEA .rbp 16)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_29 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (29 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .r8) (.imm 16)),6⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_31 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (31 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_32 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (32 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .r12 (siteRip (-3839))),7⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_33 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (33 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .r13) (.imm 4)),6⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_34 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (34 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rsi) (siteMem .rbp 0)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_35 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (35 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .test .q (.reg .rsi) (.reg .rsi)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_36 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (36 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .e 56),2⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_37 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (37 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .r14) (.imm 2)),6⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_38 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (38 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .rax) (.imm 1)),5⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_39 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (39 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .rsi) (.imm 256)),7⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_40 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (40 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.cmov .b .q .r14 (.reg .rax)),4⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_41 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (41 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rsp)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_42 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (42 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r14)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_44 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (44 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_45 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (45 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rsi) (.reg .r12)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_46 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (46 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r13)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_47 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (47 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rcx) (.reg .rsp)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_48 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (48 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .r8) (.reg .r14)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_50 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (50 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

private theorem wrapper_site_51 (s : Cpu) (live : s.ms = none) :
    (step (instructionAt (51 : Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rax) (.reg .r15)),3⟩ s).regs.rsp = s.regs.rsp
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_interior_rsp {s : Cpu} (live : s.ms = none) (i : Site)
    (lo : 7 ≤ i.val) (hi : i.val ≤ 51)
    (a : i.val ≠ 18) (b : i.val ≠ 30) (c : i.val ≠ 43) (d : i.val ≠ 49) :
    (step (instructionAt i) s).regs.rsp = s.regs.rsp := by
  have member := wrapper_interior_member i lo hi a b c d
  simp only [interior,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wrapper_site_7 s live
  · exact wrapper_site_8 s live
  · exact wrapper_site_9 s live
  · exact wrapper_site_10 s live
  · exact wrapper_site_11 s live
  · exact wrapper_site_12 s live
  · exact wrapper_site_13 s live
  · exact wrapper_site_14 s live
  · exact wrapper_site_15 s live
  · exact wrapper_site_16 s live
  · exact wrapper_site_17 s live
  · exact wrapper_site_19 s live
  · exact wrapper_site_20 s live
  · exact wrapper_site_21 s live
  · exact wrapper_site_22 s live
  · exact wrapper_site_23 s live
  · exact wrapper_site_24 s live
  · exact wrapper_site_25 s live
  · exact wrapper_site_26 s live
  · exact wrapper_site_27 s live
  · exact wrapper_site_28 s live
  · exact wrapper_site_29 s live
  · exact wrapper_site_31 s live
  · exact wrapper_site_32 s live
  · exact wrapper_site_33 s live
  · exact wrapper_site_34 s live
  · exact wrapper_site_35 s live
  · exact wrapper_site_36 s live
  · exact wrapper_site_37 s live
  · exact wrapper_site_38 s live
  · exact wrapper_site_39 s live
  · exact wrapper_site_40 s live
  · exact wrapper_site_41 s live
  · exact wrapper_site_42 s live
  · exact wrapper_site_44 s live
  · exact wrapper_site_45 s live
  · exact wrapper_site_46 s live
  · exact wrapper_site_47 s live
  · exact wrapper_site_48 s live
  · exact wrapper_site_50 s live
  · exact wrapper_site_51 s live


theorem wrapper_site_stack_0 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (0 : Site)) s).ms = none) :
    (step (instructionAt (0 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_1 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (1 : Site)) s).ms = none) :
    (step (instructionAt (1 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_2 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (2 : Site)) s).ms = none) :
    (step (instructionAt (2 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_3 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (3 : Site)) s).ms = none) :
    (step (instructionAt (3 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_4 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (4 : Site)) s).ms = none) :
    (step (instructionAt (4 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_5 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (5 : Site)) s).ms = none) :
    (step (instructionAt (5 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_6 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (6 : Site)) s).ms = none) :
    (step (instructionAt (6 : Site)) s).regs.rsp = s.regs.rsp - 24#64 := by
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).regs.rsp = _
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_18 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (18 : Site)) s).ms = none) :
    (step (instructionAt (18 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-703))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-703))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_30 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (30 : Site)) s).ms = none) :
    (step (instructionAt (30 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-757))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-757))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_43 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (43 : Site)) s).ms = none) :
    (step (instructionAt (43 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-5871))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-5871))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_49 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (49 : Site)) s).ms = none) :
    (step (instructionAt (49 : Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-835))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-835))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_52 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (52 : Site)) s).ms = none) :
    (step (instructionAt (52 : Site)) s).regs.rsp = s.regs.rsp + 24#64 := by
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).regs.rsp = _
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_53 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (53 : Site)) s).ms = none) :
    (step (instructionAt (53 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_54 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (54 : Site)) s).ms = none) :
    (step (instructionAt (54 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_55 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (55 : Site)) s).ms = none) :
    (step (instructionAt (55 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_56 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (56 : Site)) s).ms = none) :
    (step (instructionAt (56 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_57 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (57 : Site)) s).ms = none) :
    (step (instructionAt (57 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_58 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (58 : Site)) s).ms = none) :
    (step (instructionAt (58 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem wrapper_site_stack_59 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (59 : Site)) s).ms = none) :
    (step (instructionAt (59 : Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.ret),1⟩ s).regs.rsp = _
  change (step ⟨(.ret),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,site_full_mask,Flags.fromResult,Ea.addr,siteEA,siteMem,siteRip]
    at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

end Discv5.SetEndpoint.X86_64
