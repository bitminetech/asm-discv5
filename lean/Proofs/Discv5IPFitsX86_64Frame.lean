import Proofs.Discv5IPFitsX86_64RunGrants
namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
inductive Kind : Instr → Prop where
 | ro {i : Instr} : IPLAN.X86_64.ReadOnly i → Kind i
 | push (r : GPR) (n : Nat) : Kind ⟨.push .q (.reg r), n⟩
 | pop (r : GPR) (n : Nat) : Kind ⟨.pop .q (.reg r), n⟩
 | call (v : Val) : Kind ⟨.call (.rel v), 5⟩
 | store (ea : Ea) (r : GPR) (n : Nat) : Kind ⟨.mov .q (.mem ea) (.reg r), n⟩
 | storeImm (ea : Ea) (v : Val) (n : Nat) : Kind ⟨.mov .q (.mem ea) (.imm v), n⟩
 | inc (ea : Ea) (n : Nat) : Kind ⟨.un .inc .q (.mem ea), n⟩
 | incReg (r : GPR) (n : Nat) : Kind ⟨.un .inc .q (.reg r), n⟩
 | dec (r : GPR) (n : Nat) : Kind ⟨.un .dec .q (.reg r), n⟩
 | cmpByte (ea : Ea) (v : Val) (n : Nat) : Kind ⟨.bin .cmp .b (.mem ea) (.imm v), n⟩
 | cmpMR (ea : Ea) (r : GPR) (n : Nat) : Kind ⟨.bin .cmp .q (.mem ea) (.reg r), n⟩
 | cmpRM (ea : Ea) (r : GPR) (n : Nat) : Kind ⟨.bin .cmp .q (.reg r) (.mem ea), n⟩
 | orRM (ea : Ea) (r : GPR) (n : Nat) : Kind ⟨.bin .or .q (.reg r) (.mem ea), n⟩
 | shiftCL (n : Nat) : Kind ⟨.shift .shr .d (.reg .rax) .cl, n⟩
 | setcc (cc : Cc) (r : GPR) (n : Nat) : Kind ⟨.setcc cc (.reg r), n⟩
theorem caller_kind {op : Instr} (h : op ∈ instructions) : Kind op := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact Kind.push _ _ | exact Kind.pop _ _ | exact Kind.call _ | exact Kind.store _ _ _ | exact Kind.storeImm _ _ _ | exact Kind.inc _ _ | exact Kind.incReg _ _ | exact Kind.dec _ _ | exact Kind.cmpByte _ _ _ | exact Kind.cmpMR _ _ _ | exact Kind.cmpRM _ _ _ | exact Kind.orRM _ _ _ | exact Kind.shiftCL _ | exact Kind.setcc _ _ _ | exact Kind.ro (by constructor)
theorem prefix_kind {op : Instr} (h : op ∈ Discv5.Model.PrefixEqual.X86_64.instructions) : Kind op := by
  simp only [Discv5.Model.PrefixEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact Kind.push _ _ | exact Kind.pop _ _ | exact Kind.call _ | exact Kind.store _ _ _ | exact Kind.storeImm _ _ _ | exact Kind.inc _ _ | exact Kind.incReg _ _ | exact Kind.dec _ _ | exact Kind.cmpByte _ _ _ | exact Kind.cmpMR _ _ _ | exact Kind.cmpRM _ _ _ | exact Kind.orRM _ _ _ | exact Kind.shiftCL _ | exact Kind.setcc _ _ _ | exact Kind.ro (by constructor)

theorem linked_kind {op : Instr} (h : LinkedInstruction op) : Kind op := by
  rcases h with h | h | h
  · exact caller_kind h
  · exact Kind.ro (IPLAN.X86_64.instructions_readOnly h)
  · exact prefix_kind h

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem Kind.ambientEffect {op : Instr} (k : Kind op) (s : Cpu) : ambient (step op s) = ambient s := by
  cases k <;> try cases ‹IPLAN.X86_64.ReadOnly _›
  all_goals
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, ambient]
    repeat' first | rfl | split
end Discv5.IPFits.X86_64
