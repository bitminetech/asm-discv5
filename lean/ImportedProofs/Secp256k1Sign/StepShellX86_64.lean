import ImportedProofs.Secp256k1Sign.StepSizeX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

theorem shell_low (s : Cpu) (base : Word) (pc : s.rip = base+448)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let u := execute shellLow s
    u.rip = base + (if s.regs.rcx < 7 then 710 else 458) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  let u := {s with rip := s.rip + 4,flags := Flags.sub .q s.regs.rcx 7 s.flags}
  have cmp : step ⟨.bin .cmp .q (.reg .rcx) (.imm 7),4⟩ s = u := by
    rw [step_cmp_reg_imm _ _ _ live]
    simp [u,Cpu.getReg,Regs.get]
  have ip : u.rip+6 = base+458 := by
    change s.rip + 4 + 6 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have cond : Cc.b.eval u.flags = decide (s.regs.rcx < 7) :=
    below _ _ _
  simp only [shellLow,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [branch_effect u base 458 252 _ _ ip rfl live target cond]
  exact ⟨rfl,rfl,live,rfl,rfl⟩

theorem shell_high (s : Cpu) (base : Word) (pc : s.rip = base+458)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let u := execute shellHigh s
    u.rip = base + (if 8 < s.regs.rcx then 710 else 468) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  let u := {s with rip := s.rip + 4,flags := Flags.sub .q s.regs.rcx 8 s.flags}
  have cmp : step ⟨.bin .cmp .q (.reg .rcx) (.imm 8),4⟩ s = u := by
    rw [step_cmp_reg_imm _ _ _ live]
    simp [u,Cpu.getReg,Regs.get]
  have ip : u.rip+6 = base+468 := by
    change s.rip + 4 + 6 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have cond : Cc.a.eval u.flags = decide (8 < s.regs.rcx) :=
    Discv5.PacketEncode.X86_64.is_higher _ _ _
  simp only [shellHigh,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [branch_effect u base 468 242 _ _ ip rfl live target cond]
  exact ⟨rfl,rfl,live,rfl,rfl⟩

theorem shell_size (s : Cpu) (base : Word) (pc : s.rip = base+468)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let u := execute shellSize s
    u.rip = base + (if s.regs.rdx < 24 then 710 else 478) ∧
    u.regs = s.regs ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧ u.mem = s.mem := by
  let u := {s with rip := s.rip + 4,flags := Flags.sub .q s.regs.rdx 24 s.flags}
  have cmp : step ⟨.bin .cmp .q (.reg .rdx) (.imm 24),4⟩ s = u := by
    rw [step_cmp_reg_imm _ _ _ live]
    simp [u,Cpu.getReg,Regs.get]
  have ip : u.rip+6 = base+478 := by
    change s.rip + 4 + 6 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have cond : Cc.b.eval u.flags = decide (s.regs.rdx < 24) :=
    below _ _ _
  simp only [shellSize,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [branch_effect u base 478 232 _ _ ip rfl live target cond]
  exact ⟨rfl,rfl,live,rfl,rfl⟩


end Discv5.Step.X86_64
