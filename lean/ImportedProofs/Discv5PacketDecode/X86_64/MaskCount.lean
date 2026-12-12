import ImportedProofs.Discv5PacketDecode.X86_64.Setup
import ImportedProofs.Discv5PacketDecode.X86_64.SizeGuard

namespace Discv5.PacketDecode.X86_64

open X86

def maskCount : List Instr :=
  [⟨.lea .q .rcx (adr .r14 0xfffffffffffffff0#64), 4⟩,
   ⟨.mov .d (.reg .rax) (.imm 496), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩,
   ⟨.cmov .a .q .rcx (.reg .rax), 4⟩]

set_option maxRecDepth 8192 in
theorem mask_count_decodes :
    [77, 81, 86, 89].map (decode archiveTemplate) = maskCount.map some := by
  decide +kernel

private theorem exec_lea (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rcx (adr .r14 0xfffffffffffffff0#64), 4⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .r14 - 16#64), rip := s.rip + 4#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [adr, Ea.offset, Value.writeView, BitVec.sub_eq_add_neg]

private theorem exec_mov (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 496), 5⟩ s =
      {s with regs := s.regs.set .rax (496#64), rip := s.rip + 5#64} := by
  rw [step_mov_reg_imm _ _ _ live]
  rfl

private theorem exec_cmp (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩ s =
      {s with flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .rax) s.flags, rip := s.rip + 3#64} := by
  rw [step_cmp_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q]

private theorem exec_cmov (s : Cpu) (live : s.ms = none) :
    step ⟨.cmov .a .q .rcx (.reg .rax), 4⟩ s =
      {s with
        regs := s.regs.set .rcx (if Cc.a.eval s.flags then s.regs.get .rax else s.regs.get .rcx)
        rip := s.rip + 4#64} := by
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Value.trunc_q,
    Cpu.setReg, Cpu.setRip, Value.writeView]

/-- Native mask length and preserved registers at the first descriptor store. -/
theorem mask_count_state (s : Cpu) (live : s.ms = none) (bound : 16 ≤ (s.regs.get .r14).toNat) :
    let out := runLinear maskCount s
    out.rip = s.rip + 16#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = (s.regs.set .rax 496).set .rcx (BitVec.ofNat 64 (min ((s.regs.get .r14).toNat - 16) 496)) := by
  have width : (s.regs.get .r14 - 16#64).toNat = (s.regs.get .r14).toNat - 16 :=
    BitVec.toNat_sub_of_le bound
  simp only [runLinear, maskCount, List.foldl_cons, List.foldl_nil]
  rw [exec_lea _ live, exec_mov, exec_cmp, exec_cmov] <;> try exact live
  simp [live, BitVec.add_assoc, Regs.get_set_ne, above64, width]
  split
  · rename_i large
    have small : 496 ≤ (s.regs.get .r14).toNat - 16 := by omega
    rw [Nat.min_eq_right small]
    cases s.regs
    rfl
  · rename_i small
    have limit : (s.regs.get .r14).toNat - 16 ≤ 496 := by omega
    rw [Nat.min_eq_left limit, ← width, BitVec.ofNat_toNat]
    cases s.regs
    rfl

end Discv5.PacketDecode.X86_64
