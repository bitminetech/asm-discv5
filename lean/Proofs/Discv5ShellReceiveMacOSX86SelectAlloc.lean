import Proofs.Discv5ShellReceiveMacOSX86SelectBits
import Std.Tactic.BVDecide

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def allocateSelect : List Instr :=
  [⟨.mov .d (.reg .r15) (.mem (atStack 152)), 8⟩,
   ⟨.bin .cmp .d (.reg .r15) (.mem (atStack 160)), 8⟩,
   ⟨.cmov .b .d .r15 (.mem (atStack 160)), 9⟩,
   ⟨.mov .d (.reg .rdi) (.reg .r15), 3⟩,
   ⟨.shift .shr .d (.reg .rdi) (.imm8 5), 3⟩,
   ⟨.un .inc .d (.reg .rdi), 2⟩,
   ⟨.mov .d (.reg .rsi) (.imm 4), 5⟩]

theorem select_allocation_decode :
    ((linkedSites.drop 79).take 7).map Prod.snd = allocateSelect := by decide +kernel

theorem select_allocation (s : Cpu) (live : s.ms = none) :
    let fd := s.mem.readSize .d (s.regs.rsp + 152)
    let kq := s.mem.readSize .d (s.regs.rsp + 160)
    let last := if (Value.trunc .d fd).ult (Value.trunc .d kq)
      then Value.trunc .d kq else Value.trunc .d fd
    let out := allocateSelect.foldl (fun t ins => step ins t) s
    out.rip = s.rip + 38 ∧ out.mem = s.mem ∧
      out.regs.r15 = last ∧ out.regs.rdi = last.ushiftRight 5 + 1 ∧
      out.regs.rsi = 4 := by
  simp only [allocateSelect, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.undefBit, Value.writeView,
    wellFormed2, Operand.isMem, Regs.get, Regs.set, atStack, Ea.addr, Ea.offset,
    Value.trunc, BitVec.add_assoc, Flags.shiftCount, Flags.sub, Flags.subCF, Cc.eval]
  generalize s.mem.readSize .d (s.regs.rsp + 152#64) = a
  generalize s.mem.readSize .d (s.regs.rsp + 160#64) = b
  simp only [Value.uval, Value.trunc, Flags.addResult, Size.mask, BitVec.ult, decide_eq_true_eq]
  simp only [show ∀ x : Val, (x &&& 4294967295) &&& 4294967295 = x &&& 4294967295 by intro x; simp [BitVec.and_assoc]]
  have narrow (x : Val) :
      (((x &&& 4294967295#64).ushiftRight 5 + 1#64) &&& 4294967295#64) =
        (x &&& 4294967295#64).ushiftRight 5 + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change _ &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.mod_eq_of_lt
    have bound : x.toNat &&& 4294967295 ≤ 4294967295 := Nat.and_le_right
    rw [BitVec.toNat_add, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_and]
    change ((x.toNat &&& 4294967295) / 32 + 1) % 2^64 < 2^32
    omega
  have shrMask (x : Val) :
      ((x &&& 4294967295#64).ushiftRight 5) &&& 4294967295#64 =
        (x &&& 4294967295#64).ushiftRight 5 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change _ &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.mod_eq_of_lt
    have bound : x.toNat &&& 4294967295 ≤ 4294967295 := Nat.and_le_right
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.lt_succ_of_le bound)
  have complete (x : Val) :
      (((x &&& 4294967295#64).ushiftRight 5 &&& 4294967295#64) + 1#64) &&& 4294967295#64 =
        (x &&& 4294967295#64).ushiftRight 5 + 1#64 := by
    rw [shrMask, narrow]
  split <;> simp only [show ∀ x : Val, (x >>> (5 : Nat)) = x.ushiftRight 5 by intro x; rfl]
  · refine ⟨trivial, complete b, rfl⟩
  · have idempotent : a &&& 4294967295#64 &&& 4294967295#64 = a &&& 4294967295#64 := by
      simp [BitVec.and_assoc]
    refine ⟨idempotent, ?_, rfl⟩
    change (((a &&& 4294967295#64 &&& 4294967295#64).ushiftRight 5 &&& 4294967295#64) +
      1#64) &&& 4294967295#64 = (a &&& 4294967295#64).ushiftRight 5 + 1#64
    simpa only [idempotent] using complete a

end Discv5.ShellReceive.MacOS.X86_64
