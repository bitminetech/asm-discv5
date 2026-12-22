import ImportedProofs.Secp256k1Sign.StepAddressGuardX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 3000
set_option maxHeartbeats 550000

theorem keyEmpty_effect (s : Cpu) (base : Word) (pc : s.rip = base+349)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute keyEmpty s
    t.rip = base+(if s.mem.readSize .q (position s+16) = 0 then 710 else 362) ∧
    t.regs.r8 = s.mem.readSize .q (position s+16) ∧ Guarded s t := by
  simp only [keyEmpty,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_test_reg_reg _ _ _ (by exact live)]
  rw [guard_branch _ base 362 348 710 6 .e (s.mem.readSize .q (position s+16) = 0)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      apply Bool.eq_iff_iff.mpr
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Regs.get,Regs.set,Ea.addr,Ea.offset,fromReg,position])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get,Ea.addr,position]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem keyCap_effect (s : Cpu) (base : Word) (pc : s.rip = base+362)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute keyCap s
    t.rip = base+(if 16 < s.regs.r8 then 710 else 372) ∧
    t.regs.r8 = s.regs.r8 ∧ Guarded s t := by
  simp only [keyCap,execute,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 372 338 710 6 .a (16 < s.regs.r8)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,
        Discv5.PacketEncode.X86_64.is_higher])]
  simp [Cpu.setRip]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem valueCap_effect (s : Cpu) (base : Word) (pc : s.rip = base+372)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute valueCap s
    t.rip = base+(if 64 < s.mem.readSize .q (position s+40) then 710 else 386) ∧
    t.regs.r9 = s.mem.readSize .q (position s+40) ∧ t.regs.r8 = s.regs.r8 ∧ Guarded s t := by
  simp only [valueCap,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 386 324 710 6 .a (64 < s.mem.readSize .q (position s+40))
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,Ea.addr,position,
        Discv5.PacketEncode.X86_64.is_higher])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get,Ea.addr,position]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def valueFitShift (delta : Word) : List Instr :=
  [⟨.lea .q .r10 (fromReg .rdx delta),4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩,
   ⟨.jcc .a 311,6⟩]

theorem valueFitShift_effect (delta : Word) (s : Cpu) (base : Word) (pc : s.rip = base+386)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute (valueFitShift delta) s
    t.rip = base+(if s.regs.rdx + delta < s.regs.r9 then 710 else 399) ∧
    t.regs.r8 = s.regs.r8 ∧ Guarded s t := by
  simp only [valueFitShift,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ _ _ (by exact live) rfl,
    step_cmp_reg_reg _ _ _ (by exact live)]
  rw [guard_branch _ base 399 311 710 6 .a (s.regs.rdx + delta < s.regs.r9)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,
        Discv5.PacketEncode.X86_64.is_higher])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem valueFit_effect (s : Cpu) (base : Word) (pc : s.rip = base+386)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute valueFit s
    t.rip = base+(if s.regs.rdx + (-48) < s.regs.r9 then 710 else 399) ∧
    t.regs.r8 = s.regs.r8 ∧ Guarded s t :=
  valueFitShift_effect (-48) s base pc live hit

theorem keySetup_effect (s : Cpu) (base : Word) (pc : s.rip = base+399)
    (live : s.ms = none) :
    let t := execute keySetup s
    t.rip = base+406 ∧
    t.regs.rdi = position s+24 ∧ t.regs.rsi = s.regs.r8 ∧ Frame s t := by
  simp only [keySetup,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ _ _ (by exact live) rfl,
    step_mov_reg_reg _ _ _ (by exact live)]
  simp [pc,BitVec.add_assoc,Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,position]
  exact ⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Step.X86_64
