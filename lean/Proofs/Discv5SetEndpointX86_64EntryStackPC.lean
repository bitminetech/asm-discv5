import Proofs.Discv5SetEndpointX86_64StackPC

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option Elab.async false

private def pcEA (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def pcMem (base : GPR) (disp : Address) : Operand := .mem (pcEA base disp)
private def pcIndexed (base index : GPR) (disp : Address) : Ea := {base := some base, index := some index, disp}

theorem entry_site_pc_0 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (0 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (0 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_1 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (1 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (1 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_2 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (2 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (2 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_3 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (3 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (3 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_4 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (4 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (4 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_5 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (5 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (5 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_6 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (6 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (6 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_7 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (7 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (7 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rbx) (.reg .rdi)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rbx) (.reg .rdi)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_8 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (8 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (8 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rbp) (.reg .rsi)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rbp) (.reg .rsi)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_9 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (9 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (9 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .r12) (.reg .rdx)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .r12) (.reg .rdx)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_10 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (10 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (10 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .r13) (.reg .rcx)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .r13) (.reg .rcx)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_11 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (11 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (11 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .r14) (.reg .r8)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .r14) (.reg .r8)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_12 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (12 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (12 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rbx 496)),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rbx 496)),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_13 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (13 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (13 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.mov .q (pcMem .rsp 0) (.reg .rax)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.mov .q (pcMem .rsp 0) (.reg .rax)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_14 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (14 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (14 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .xor .d (.reg .r15) (.reg .r15)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .xor .d (.reg .r15) (.reg .r15)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_15 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (15 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (15 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .cmp .q (.reg .r15) (pcMem .rsp 0)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .cmp .q (.reg .r15) (pcMem .rsp 0)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_16 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (16 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (16 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (16 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (65) := by
  change (step ⟨(.jcc .ae 63),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .ae 63),2⟩ s).rip = s.rip + BitVec.ofInt 64 (65)
  change (step ⟨(.jcc .ae 63),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_17 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (17 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (17 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.imulr .q .rax (.reg .r15) (some 96)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.imulr .q .rax (.reg .r15) (some 96)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_18 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (18 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (18 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (8) := by
  change (step ⟨(.lea .q .r8 (pcIndexed .rbx .rax 504)),8⟩ s).rip = s.rip + BitVec.ofInt 64 (8)
  change (step ⟨(.lea .q .r8 (pcIndexed .rbx .rax 504)),8⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_19 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (19 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (19 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.movx .zero .d .b .r9 (pcMem .r8 0)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.movx .zero .d .b .r9 (pcMem .r8 0)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_20 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (20 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (20 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.lea .q .r10 (pcEA .r8 8)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.lea .q .r10 (pcEA .r8 8)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_21 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (21 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (21 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.bin .xor .d (.reg .rcx) (.reg .rcx)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.bin .xor .d (.reg .rcx) (.reg .rcx)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_22 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (22 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (22 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .cmp .q (.reg .rcx) (.reg .r9)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .cmp .q (.reg .rcx) (.reg .r9)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_23 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (23 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (23 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (23 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (28) := by
  change (step ⟨(.jcc .ae 26),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .ae 26),2⟩ s).rip = s.rip + BitVec.ofInt 64 (28)
  change (step ⟨(.jcc .ae 26),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_24 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (24 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (24 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .cmp .q (.reg .rcx) (.reg .r12)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .cmp .q (.reg .rcx) (.reg .r12)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_25 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (25 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (25 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (25 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (46) := by
  change (step ⟨(.jcc .ae 44),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .ae 44),2⟩ s).rip = s.rip + BitVec.ofInt 64 (46)
  change (step ⟨(.jcc .ae 44),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_26 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (26 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (26 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.movx .zero .d .b .rax (.mem (pcIndexed .r10 .rcx 0))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.movx .zero .d .b .rax (.mem (pcIndexed .r10 .rcx 0))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_27 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (27 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (27 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.movx .zero .d .b .rdx (.mem (pcIndexed .rbp .rcx 0))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.movx .zero .d .b .rdx (.mem (pcIndexed .rbp .rcx 0))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_28 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (28 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (28 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.bin .cmp .d (.reg .rax) (.reg .rdx)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.bin .cmp .d (.reg .rax) (.reg .rdx)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_29 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (29 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (29 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (29 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (14) := by
  change (step ⟨(.jcc .b 12),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .b 12),2⟩ s).rip = s.rip + BitVec.ofInt 64 (14)
  change (step ⟨(.jcc .b 12),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_30 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (30 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (30 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (30 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (30) := by
  change (step ⟨(.jcc .a 28),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .a 28),2⟩ s).rip = s.rip + BitVec.ofInt 64 (30)
  change (step ⟨(.jcc .a 28),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_31 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (31 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (31 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.un .inc .q (.reg .rcx)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.un .inc .q (.reg .rcx)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_32 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (32 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (32 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (-29) := by
  change (step ⟨(.jmp (.rel (-31))),2⟩ s).rip = s.rip + BitVec.ofInt 64 (-29)
  change (step ⟨(.jmp (.rel (-31))),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_33 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (33 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (33 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.bin .cmp .q (.reg .r9) (.reg .r12)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.bin .cmp .q (.reg .r9) (.reg .r12)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_34 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (34 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (34 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (34 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (97) := by
  change (step ⟨(.jcc .e 95),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .e 95),2⟩ s).rip = s.rip + BitVec.ofInt 64 (97)
  change (step ⟨(.jcc .e 95),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_35 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (35 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (35 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.un .inc .q (.reg .r15)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.un .inc .q (.reg .r15)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_36 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (36 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (36 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (-67) := by
  change (step ⟨(.jmp (.rel (-69))),2⟩ s).rip = s.rip + BitVec.ofInt 64 (-67)
  change (step ⟨(.jmp (.rel (-69))),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_37 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (37 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (37 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.bin .cmp .q (pcMem .rsp 0) (.imm 16)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.bin .cmp .q (pcMem .rsp 0) (.imm 16)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_38 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (38 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (38 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (6) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (38 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (148) := by
  change (step ⟨(.jcc .ae 142),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6) ∨ (step ⟨(.jcc .ae 142),6⟩ s).rip = s.rip + BitVec.ofInt 64 (148)
  change (step ⟨(.jcc .ae 142),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_39 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (39 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (39 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (64) := by
  change (step ⟨(.jmp (.rel 62)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (64)
  change (step ⟨(.jmp (.rel 62)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_40 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (40 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (40 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.bin .cmp .q (pcMem .rsp 0) (.imm 16)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.bin .cmp .q (pcMem .rsp 0) (.imm 16)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_41 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (41 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (41 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (6) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (41 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (135) := by
  change (step ⟨(.jcc .ae 129),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6) ∨ (step ⟨(.jcc .ae 129),6⟩ s).rip = s.rip + BitVec.ofInt 64 (135)
  change (step ⟨(.jcc .ae 129),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_42 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (42 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (42 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rsp 0)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rsp 0)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_43 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (43 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (43 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .q (pcMem .rsp 8) (.reg .rax)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .q (pcMem .rsp 8) (.reg .rax)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_44 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (44 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (44 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.bin .cmp .q (pcMem .rsp 8) (.reg .r15)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.bin .cmp .q (pcMem .rsp 8) (.reg .r15)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_45 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (45 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (45 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step (Discv5.EntrySet.X86_64.instructionAt (45 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (37) := by
  change (step ⟨(.jcc .be 35),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2) ∨ (step ⟨(.jcc .be 35),2⟩ s).rip = s.rip + BitVec.ofInt 64 (37)
  change (step ⟨(.jcc .be 35),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_46 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (46 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (46 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (6) := by
  change (step ⟨(.imulr .q .rax (pcMem .rsp 8) (some 96)),6⟩ s).rip = s.rip + BitVec.ofInt 64 (6)
  change (step ⟨(.imulr .q .rax (pcMem .rsp 8) (some 96)),6⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_47 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (47 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (47 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (8) := by
  change (step ⟨(.lea .q .rdi (pcIndexed .rbx .rax 504)),8⟩ s).rip = s.rip + BitVec.ofInt 64 (8)
  change (step ⟨(.lea .q .rdi (pcIndexed .rbx .rax 504)),8⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_48 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (48 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (48 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.lea .q .rsi (pcEA .rdi (-96))),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.lea .q .rsi (pcEA .rdi (-96))),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_49 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (49 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (49 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .d (.reg .rdx) (.imm 96)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .d (.reg .rdx) (.imm 96)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_50 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (50 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (50 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (-5407) := by
  change (step ⟨(.call (.rel (-5412))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-5407)
  change (step ⟨(.call (.rel (-5412))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_51 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (51 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (51 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.un .dec .q (pcMem .rsp 8)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.un .dec .q (pcMem .rsp 8)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_52 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (52 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (52 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (-40) := by
  change (step ⟨(.jmp (.rel (-42))),2⟩ s).rip = s.rip + BitVec.ofInt 64 (-40)
  change (step ⟨(.jmp (.rel (-42))),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_53 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (53 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (53 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.un .inc .q (pcMem .rsp 0)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.un .inc .q (pcMem .rsp 0)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_54 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (54 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (54 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rsp 0)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rsp 0)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_55 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (55 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (55 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.mov .q (pcMem .rbx 496) (.reg .rax)),7⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.mov .q (pcMem .rbx 496) (.reg .rax)),7⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_56 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (56 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (56 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.imulr .q .rax (.reg .r15) (some 96)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.imulr .q .rax (.reg .r15) (some 96)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_57 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (57 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (57 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (8) := by
  change (step ⟨(.lea .q .rax (pcIndexed .rbx .rax 504)),8⟩ s).rip = s.rip + BitVec.ofInt 64 (8)
  change (step ⟨(.lea .q .rax (pcIndexed .rbx .rax 504)),8⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_58 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (58 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (58 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .q (pcMem .rsp 16) (.reg .rax)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .q (pcMem .rsp 16) (.reg .rax)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_59 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (59 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (59 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .b (pcMem .rax 0) (.reg .r12)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .b (pcMem .rax 0) (.reg .r12)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_60 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (60 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (60 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.mov .b (pcMem .rax 1) (.reg .r14)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.mov .b (pcMem .rax 1) (.reg .r14)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_61 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (61 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (61 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.lea .q .rdi (pcEA .rax 8)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.lea .q .rdi (pcEA .rax 8)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_62 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (62 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (62 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rsi) (.reg .rbp)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rsi) (.reg .rbp)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_63 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (63 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (63 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r12)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r12)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_64 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (64 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (64 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (-5468) := by
  change (step ⟨(.call (.rel (-5473))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-5468)
  change (step ⟨(.call (.rel (-5473))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_65 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (65 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (65 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rsp 16)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .q (.reg .rax) (pcMem .rsp 16)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_66 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (66 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (66 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.lea .q .rdi (pcEA .rax 24)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.lea .q .rdi (pcEA .rax 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_67 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (67 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (67 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rsi) (.reg .r13)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rsi) (.reg .r13)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_68 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (68 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (68 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (3) := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r14)),3⟩ s).rip = s.rip + BitVec.ofInt 64 (3)
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r14)),3⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_69 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (69 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (69 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (-5488) := by
  change (step ⟨(.call (.rel (-5493))),5⟩ s).rip = s.rip + BitVec.ofInt 64 (-5488)
  change (step ⟨(.call (.rel (-5493))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_70 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (70 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (70 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.bin .xor .d (.reg .rax) (.reg .rax)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.bin .xor .d (.reg .rax) (.reg .rax)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_71 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (71 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (71 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (7) := by
  change (step ⟨(.jmp (.rel 5)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (7)
  change (step ⟨(.jmp (.rel 5)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_72 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (72 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (72 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (5) := by
  change (step ⟨(.mov .d (.reg .rax) (.imm 1)),5⟩ s).rip = s.rip + BitVec.ofInt 64 (5)
  change (step ⟨(.mov .d (.reg .rax) (.imm 1)),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_73 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (73 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (73 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (4) := by
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).rip = s.rip + BitVec.ofInt 64 (4)
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_74 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (74 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (74 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_75 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (75 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (75 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_76 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (76 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (76 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_77 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (77 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (77 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (2) := by
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).rip = s.rip + BitVec.ofInt 64 (2)
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_78 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (78 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (78 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

theorem entry_site_pc_79 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (79 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (79 : Discv5.EntrySet.X86_64.Site)) s).rip = s.rip + BitVec.ofInt 64 (1) := by
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).rip = s.rip + BitVec.ofInt 64 (1)
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,
    Flags.fromResult,Ea.addr,pcEA,pcMem,pcIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get] | bv_decide

end Discv5.SetEndpoint.X86_64
