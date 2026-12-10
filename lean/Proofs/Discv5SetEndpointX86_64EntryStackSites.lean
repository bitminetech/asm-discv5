import Proofs.Discv5SetEndpointX86_64StackSites

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option Elab.async false

private theorem entry_full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes
private def entryEA (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def entryMem (base : GPR) (disp : Address) : Operand := .mem (entryEA base disp)
private def entryIndexed (base index : GPR) (disp : Address) : Ea := {base := some base, index := some index, disp}

theorem entry_site_stack_0 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (0 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (0 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_1 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (1 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (1 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_2 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (2 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (2 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_3 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (3 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (3 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_4 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (4 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (4 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_5 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (5 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (5 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).regs.rsp = _
  change (step ⟨(.push .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_6 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (6 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (6 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 24#64 := by
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).regs.rsp = _
  change (step ⟨(.bin .sub .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_7 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (7 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rbx) (.reg .rdi)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_8 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (8 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rbp) (.reg .rsi)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_9 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (9 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .r12) (.reg .rdx)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_10 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (10 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .r13) (.reg .rcx)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_11 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (11 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .r14) (.reg .r8)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_12 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (12 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rax) (entryMem .rbx 496)),7⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_13 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (13 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (entryMem .rsp 0) (.reg .rax)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_14 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (14 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .xor .d (.reg .r15) (.reg .r15)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_15 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (15 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .r15) (entryMem .rsp 0)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_16 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (16 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ae 63),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_17 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (17 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.imulr .q .rax (.reg .r15) (some 96)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_18 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (18 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .r8 (entryIndexed .rbx .rax 504)),8⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_19 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (19 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.movx .zero .d .b .r9 (entryMem .r8 0)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_20 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (20 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .r10 (entryEA .r8 8)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_21 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (21 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .xor .d (.reg .rcx) (.reg .rcx)),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_22 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (22 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .rcx) (.reg .r9)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_23 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (23 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ae 26),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_24 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (24 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .rcx) (.reg .r12)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_25 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (25 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ae 44),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_26 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (26 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.movx .zero .d .b .rax (.mem (entryIndexed .r10 .rcx 0))),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_27 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (27 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.movx .zero .d .b .rdx (.mem (entryIndexed .rbp .rcx 0))),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_28 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (28 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .d (.reg .rax) (.reg .rdx)),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_29 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (29 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .b 12),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_30 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (30 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .a 28),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_31 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (31 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.un .inc .q (.reg .rcx)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_32 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (32 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jmp (.rel (-31))),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_33 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (33 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (.reg .r9) (.reg .r12)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_34 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (34 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .e 95),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_35 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (35 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.un .inc .q (.reg .r15)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_36 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (36 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jmp (.rel (-69))),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_37 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (37 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (entryMem .rsp 0) (.imm 16)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_38 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (38 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ae 142),6⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_39 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (39 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jmp (.rel 62)),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_40 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (40 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (entryMem .rsp 0) (.imm 16)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_41 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (41 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .ae 129),6⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_42 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (42 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rax) (entryMem .rsp 0)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_43 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (43 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (entryMem .rsp 8) (.reg .rax)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_44 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (44 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .cmp .q (entryMem .rsp 8) (.reg .r15)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_45 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (45 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jcc .be 35),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_46 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (46 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.imulr .q .rax (entryMem .rsp 8) (some 96)),6⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_47 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (47 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rdi (entryIndexed .rbx .rax 504)),8⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_48 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (48 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rsi (entryEA .rdi (-96))),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_49 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (49 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .rdx) (.imm 96)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_50 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (50 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (50 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-5412))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-5412))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_51 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (51 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.un .dec .q (entryMem .rsp 8)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_52 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (52 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jmp (.rel (-42))),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_53 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (53 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.un .inc .q (entryMem .rsp 0)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_54 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (54 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rax) (entryMem .rsp 0)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_55 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (55 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (entryMem .rbx 496) (.reg .rax)),7⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_56 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (56 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.imulr .q .rax (.reg .r15) (some 96)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_57 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (57 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rax (entryIndexed .rbx .rax 504)),8⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_58 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (58 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (entryMem .rsp 16) (.reg .rax)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_59 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (59 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .b (entryMem .rax 0) (.reg .r12)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_60 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (60 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .b (entryMem .rax 1) (.reg .r14)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_61 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (61 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rdi (entryEA .rax 8)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_62 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (62 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rsi) (.reg .rbp)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_63 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (63 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r12)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_64 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (64 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (64 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-5473))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-5473))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_65 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (65 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rax) (entryMem .rsp 16)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_66 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (66 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.lea .q .rdi (entryEA .rax 24)),4⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_67 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (67 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rsi) (.reg .r13)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_68 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (68 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .q (.reg .rdx) (.reg .r14)),3⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_69 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (69 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (69 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp - 8#64 := by
  change (step ⟨(.call (.rel (-5493))),5⟩ s).regs.rsp = _
  change (step ⟨(.call (.rel (-5493))),5⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_70 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (70 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.bin .xor .d (.reg .rax) (.reg .rax)),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_71 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (71 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.jmp (.rel 5)),2⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_72 (s : Cpu) (live : s.ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (72 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp := by
  change (step ⟨(.mov .d (.reg .rax) (.imm 1)),5⟩ s).regs.rsp = _
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed]
  all_goals repeat first | split | simp [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_73 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (73 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (73 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 24#64 := by
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).regs.rsp = _
  change (step ⟨(.bin .add .q (.reg .rsp) (.imm 24)),4⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_74 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (74 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (74 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r15)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_75 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (75 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (75 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r14)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_76 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (76 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (76 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r13)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_77 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (77 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (77 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .r12)),2⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_78 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (78 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (78 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .rbp)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_79 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (79 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (79 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).regs.rsp = _
  change (step ⟨(.pop .q (.reg .rbx)),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

theorem entry_site_stack_80 (s : Cpu) (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt (80 : Discv5.EntrySet.X86_64.Site)) s).ms = none) :
    (step (Discv5.EntrySet.X86_64.instructionAt (80 : Discv5.EntrySet.X86_64.Site)) s).regs.rsp = s.regs.rsp + 8#64 := by
  change (step ⟨(.ret),1⟩ s).regs.rsp = _
  change (step ⟨(.ret),1⟩ s).ms = none at nextLive
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.writeOperand,
    Cpu.readOperand,Cpu.readMem,Cpu.writeMem,Cpu.halt,Cpu.setFlags,Cpu.undefBit,Regs.set,Regs.get,
    wellFormed2,Operand.isMem,Flags.logic,Flags.sub,Flags.add,Flags.subResult,Flags.addResult,Cpu.getReg,Value.trunc,entry_full_mask,
    Flags.fromResult,Ea.addr,entryEA,entryMem,entryIndexed] at nextLive ⊢
  all_goals repeat first | split at nextLive | split | simp_all [Cpu.halt,Cpu.setRip,Cpu.setRipChecked,Regs.get]

end Discv5.SetEndpoint.X86_64
