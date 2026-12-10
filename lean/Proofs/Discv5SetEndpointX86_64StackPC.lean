import Proofs.Discv5SetEndpointX86_64EntryStackSites

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option Elab.async false

private def pcEA (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def pcMem (base : GPR) (disp : Address) : Operand := .mem (pcEA base disp)
private def pcRip (disp : Address) : Ea := {ripRel := true, disp}

theorem wrapper_site_pc_0 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (0 : Site)) s).ms = none) :
    (step (instructionAt (0 : Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_1 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (1 : Site)) s).ms = none) :
    (step (instructionAt (1 : Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_2 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (2 : Site)) s).ms = none) :
    (step (instructionAt (2 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_3 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (3 : Site)) s).ms = none) :
    (step (instructionAt (3 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_4 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (4 : Site)) s).ms = none) :
    (step (instructionAt (4 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_5 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (5 : Site)) s).ms = none) :
    (step (instructionAt (5 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_6 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (6 : Site)) s).ms = none) :
    (step (instructionAt (6 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_7 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (7 : Site)) s).ms = none) :
    (step (instructionAt (7 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rbx) (.reg .rdi)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rbx) (.reg .rdi)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_8 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (8 : Site)) s).ms = none) :
    (step (instructionAt (8 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rbp) (.reg .rsi)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rbp) (.reg .rsi)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_9 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (9 : Site)) s).ms = none) :
    (step (instructionAt (9 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .xor .d (.reg .r15) (.reg .r15)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .xor .d (.reg .r15) (.reg .r15)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_10 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (10 : Site)) s).ms = none) :
    (step (instructionAt (10 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rbp 8)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rbp 8)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_11 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (11 : Site)) s).ms = none) :
    (step (instructionAt (11 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .cmp .q (.reg .rax) (.imm 4)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .cmp .q (.reg .rax) (.imm 4)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_12 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (12 : Site)) s).ms = none) :
    (step (instructionAt (12 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (instructionAt (12 : Site)) s).rip = s.rip + BitVec.ofInt 64 (50) := by
  change (step ⟨(.jcc .ne 48),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .ne 48),2⟩ s).rip = s.rip + BitVec.ofInt 64 (50)
  change (step ⟨(.jcc .ne 48),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_13 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (13 : Site)) s).ms = none) :
    (step (instructionAt (13 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_14 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (14 : Site)) s).ms = none) :
    (step (instructionAt (14 : Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.lea .q .rsi (pcRip (-3767))),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.lea .q .rsi (pcRip (-3767))),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_15 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (15 : Site)) s).ms = none) :
    (step (instructionAt (15 : Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .d (.reg .rdx) (.imm 2)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .d (.reg .rdx) (.imm 2)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_16 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (16 : Site)) s).ms = none) :
    (step (instructionAt (16 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.lea .q .rcx (pcEA .rbp 16)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.lea .q .rcx (pcEA .rbp 16)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_17 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (17 : Site)) s).ms = none) :
    (step (instructionAt (17 : Site)) s).rip = s.rip + BitVec.ofInt 64 (6) := by
  change (step ⟨(.mov .d (.reg .r8) (.imm 4)),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6)
  change (step ⟨(.mov .d (.reg .r8) (.imm 4)),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_18 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (18 : Site)) s).ms = none) :
    (step (instructionAt (18 : Site)) s).rip = s.rip + BitVec.ofInt 64 (-698) := by
  change (step ⟨(.call (.rel (-703))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-698)
  change (step ⟨(.call (.rel (-703))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_19 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (19 : Site)) s).ms = none) :
    (step (instructionAt (19 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_20 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (20 : Site)) s).ms = none) :
    (step (instructionAt (20 : Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.lea .q .r12 (pcRip (-3793))),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.lea .q .r12 (pcRip (-3793))),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_21 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (21 : Site)) s).ms = none) :
    (step (instructionAt (21 : Site)) s).rip = s.rip + BitVec.ofInt 64 (6) := by
  change (step ⟨(.mov .d (.reg .r13) (.imm 3)),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6)
  change (step ⟨(.mov .d (.reg .r13) (.imm 3)),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_22 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (22 : Site)) s).ms = none) :
    (step (instructionAt (22 : Site)) s).rip = s.rip + BitVec.ofInt 64 (54) := by
  change (step ⟨(.jmp (.rel 52)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (54)
  change (step ⟨(.jmp (.rel 52)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_23 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (23 : Site)) s).ms = none) :
    (step (instructionAt (23 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .cmp .q (.reg .rax) (.imm 6)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .cmp .q (.reg .rax) (.imm 6)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_24 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (24 : Site)) s).ms = none) :
    (step (instructionAt (24 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (instructionAt (24 : Site)) s).rip = s.rip + BitVec.ofInt 64 (113) := by
  change (step ⟨(.jcc .ne 111),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .ne 111),2⟩ s).rip = s.rip + BitVec.ofInt 64 (113)
  change (step ⟨(.jcc .ne 111),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_25 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (25 : Site)) s).ms = none) :
    (step (instructionAt (25 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_26 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (26 : Site)) s).ms = none) :
    (step (instructionAt (26 : Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.lea .q .rsi (pcRip (-3813))),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.lea .q .rsi (pcRip (-3813))),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_27 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (27 : Site)) s).ms = none) :
    (step (instructionAt (27 : Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .d (.reg .rdx) (.imm 3)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .d (.reg .rdx) (.imm 3)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_28 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (28 : Site)) s).ms = none) :
    (step (instructionAt (28 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.lea .q .rcx (pcEA .rbp 16)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.lea .q .rcx (pcEA .rbp 16)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_29 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (29 : Site)) s).ms = none) :
    (step (instructionAt (29 : Site)) s).rip = s.rip + BitVec.ofInt 64 (6) := by
  change (step ⟨(.mov .d (.reg .r8) (.imm 16)),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6)
  change (step ⟨(.mov .d (.reg .r8) (.imm 16)),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_30 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (30 : Site)) s).ms = none) :
    (step (instructionAt (30 : Site)) s).rip = s.rip + BitVec.ofInt 64 (-752) := by
  change (step ⟨(.call (.rel (-757))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-752)
  change (step ⟨(.call (.rel (-757))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_31 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (31 : Site)) s).ms = none) :
    (step (instructionAt (31 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_32 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (32 : Site)) s).ms = none) :
    (step (instructionAt (32 : Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.lea .q .r12 (pcRip (-3839))),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.lea .q .r12 (pcRip (-3839))),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_33 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (33 : Site)) s).ms = none) :
    (step (instructionAt (33 : Site)) s).rip = s.rip + BitVec.ofInt 64 (6) := by
  change (step ⟨(.mov .d (.reg .r13) (.imm 4)),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6)
  change (step ⟨(.mov .d (.reg .r13) (.imm 4)),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_34 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (34 : Site)) s).ms = none) :
    (step (instructionAt (34 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.mov .q (.reg .rsi) (pcMem .rbp 0)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.mov .q (.reg .rsi) (pcMem .rbp 0)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_35 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (35 : Site)) s).ms = none) :
    (step (instructionAt (35 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .test .q (.reg .rsi) (.reg .rsi)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .test .q (.reg .rsi) (.reg .rsi)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_36 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (36 : Site)) s).ms = none) :
    (step (instructionAt (36 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (instructionAt (36 : Site)) s).rip = s.rip + BitVec.ofInt 64 (58) := by
  change (step ⟨(.jcc .e 56),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .e 56),2⟩ s).rip = s.rip + BitVec.ofInt 64 (58)
  change (step ⟨(.jcc .e 56),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_37 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (37 : Site)) s).ms = none) :
    (step (instructionAt (37 : Site)) s).rip = s.rip + BitVec.ofInt 64 (6) := by
  change (step ⟨(.mov .d (.reg .r14) (.imm 2)),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6)
  change (step ⟨(.mov .d (.reg .r14) (.imm 2)),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_38 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (38 : Site)) s).ms = none) :
    (step (instructionAt (38 : Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .d (.reg .rax) (.imm 1)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .d (.reg .rax) (.imm 1)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_39 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (39 : Site)) s).ms = none) :
    (step (instructionAt (39 : Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.bin .cmp .q (.reg .rsi) (.imm 256)),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.bin .cmp .q (.reg .rsi) (.imm 256)),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_40 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (40 : Site)) s).ms = none) :
    (step (instructionAt (40 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.cmov .b .q .r14 (.reg .rax)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.cmov .b .q .r14 (.reg .rax)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_41 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (41 : Site)) s).ms = none) :
    (step (instructionAt (41 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rsp)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rsp)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_42 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (42 : Site)) s).ms = none) :
    (step (instructionAt (42 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r14)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r14)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_43 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (43 : Site)) s).ms = none) :
    (step (instructionAt (43 : Site)) s).rip = s.rip + BitVec.ofInt 64 (-5866) := by
  change (step ⟨(.call (.rel (-5871))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-5866)
  change (step ⟨(.call (.rel (-5871))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_44 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (44 : Site)) s).ms = none) :
    (step (instructionAt (44 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdi) (.reg .rbx)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_45 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (45 : Site)) s).ms = none) :
    (step (instructionAt (45 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rsi) (.reg .r12)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rsi) (.reg .r12)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_46 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (46 : Site)) s).ms = none) :
    (step (instructionAt (46 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r13)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r13)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_47 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (47 : Site)) s).ms = none) :
    (step (instructionAt (47 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rcx) (.reg .rsp)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rcx) (.reg .rsp)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_48 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (48 : Site)) s).ms = none) :
    (step (instructionAt (48 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .r8) (.reg .r14)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .r8) (.reg .r14)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_49 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (49 : Site)) s).ms = none) :
    (step (instructionAt (49 : Site)) s).rip = s.rip + BitVec.ofInt 64 (-830) := by
  change (step ⟨(.call (.rel (-835))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-830)
  change (step ⟨(.call (.rel (-835))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_50 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (50 : Site)) s).ms = none) :
    (step (instructionAt (50 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .or .q (.reg .r15) (.reg .rax)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_51 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (51 : Site)) s).ms = none) :
    (step (instructionAt (51 : Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rax) (.reg .r15)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rax) (.reg .r15)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_52 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (52 : Site)) s).ms = none) :
    (step (instructionAt (52 : Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_53 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (53 : Site)) s).ms = none) :
    (step (instructionAt (53 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_54 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (54 : Site)) s).ms = none) :
    (step (instructionAt (54 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_55 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (55 : Site)) s).ms = none) :
    (step (instructionAt (55 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_56 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (56 : Site)) s).ms = none) :
    (step (instructionAt (56 : Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_57 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (57 : Site)) s).ms = none) :
    (step (instructionAt (57 : Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem wrapper_site_pc_58 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (instructionAt (58 : Site)) s).ms = none) :
    (step (instructionAt (58 : Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcRip] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

end Discv5.SetEndpoint.X86_64
