import ImportedProofs.Secp256k1Sign.StepPacketGuardX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 3000
set_option maxHeartbeats 550000

def nodeFitShift (delta : Word) : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .r15 16)),4⟩,
   ⟨.lea .q .r9 (fromReg .rdx delta),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9),3⟩,
   ⟨.jcc .a 458,6⟩]

theorem nodeFitShift_effect (delta : Word) (s : Cpu) (base : Word) (pc : s.rip = base+235)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute (nodeFitShift delta) s
    t.rip = base+(if s.regs.rdx + delta < s.mem.readSize .q (position s+16) then 710 else 252) ∧
    Guarded s t := by
  simp only [nodeFitShift,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_lea _ _ _ (by exact live) rfl,
    step_cmp_reg_reg _ _ _ (by exact live)]
  rw [guard_branch _ base 252 458 710 6 .a (s.regs.rdx + delta < s.mem.readSize .q (position s+16))
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,Ea.addr,position,
        Discv5.PacketEncode.X86_64.is_higher])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get,Ea.addr,position]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem nodeFit_effect (s : Cpu) (base : Word) (pc : s.rip = base+235)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute nodeFit s
    t.rip = base+(if s.regs.rdx + (-24) < s.mem.readSize .q (position s+16) then 710 else 252) ∧
    Guarded s t :=
  nodeFitShift_effect (-24) s base pc live hit

theorem nodeDone_effect (s : Cpu) (base : Word) (pc : s.rip = base+252)
    (live : s.ms = none) (hit : canonical (base+478) = true) :
    let t := execute nodeDone s
    t.rip = base+478 ∧
    Guarded s t := by
  simp only [nodeDone,execute,List.foldl_cons,List.foldl_nil]
  rw [step_jmp_rel _ live (by simpa [pc,BitVec.add_assoc] using hit)]
  exact ⟨by simp [pc,BitVec.add_assoc],⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

theorem endpointV4_effect (s : Cpu) (base : Word) (pc : s.rip = base+294)
    (live : s.ms = none) (hit : canonical (base+314) = true) :
    let t := execute endpointV4 s
    t.rip = base+(if s.mem.readSize .q (position s+24) = 4 then 314 else 304) ∧
    t.regs.r8 = s.mem.readSize .q (position s+24) ∧ Guarded s t := by
  simp only [endpointV4,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 304 10 314 2 .e (s.mem.readSize .q (position s+24) = 4)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,Ea.addr,position,
        Discv5.PacketEncode.X86_64.is_equal])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get,Ea.addr,position]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem endpointV6_effect (s : Cpu) (base : Word) (pc : s.rip = base+304)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute endpointV6 s
    t.rip = base+(if s.regs.r8 ≠ 6 then 710 else 314) ∧
    Guarded s t := by
  simp only [endpointV6,execute,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 314 396 710 6 .ne (s.regs.r8 ≠ 6)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,
        Discv5.PacketEncode.X86_64.is_different])]
  simp [Cpu.setRip]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem portFit_effect (s : Cpu) (base : Word) (pc : s.rip = base+314)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute portFit s
    t.rip = base+(if 65536 ≤ s.mem.readSize .q (position s+16) then 710 else 328) ∧
    Guarded s t := by
  simp only [portFit,execute,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_mem_imm _ _ _ (by exact live) rfl]
  rw [guard_branch _ base 328 382 710 6 .ae (65536 ≤ s.mem.readSize .q (position s+16))
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      apply Bool.eq_iff_iff.mpr
      simp [Regs.get,Cc.eval,Flags.sub,Flags.subCF,Value.uval,BitVec.le_def,Ea.addr,Ea.offset,fromReg,position])]
  simp [Cpu.setRip]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem endpointDone_effect (s : Cpu) (base : Word) (pc : s.rip = base+328)
    (live : s.ms = none) (hit : canonical (base+478) = true) :
    let t := execute endpointDone s
    t.rip = base+478 ∧
    Guarded s t := by
  simp only [endpointDone,execute,List.foldl_cons,List.foldl_nil]
  rw [step_jmp_rel _ live (by simpa [pc,BitVec.add_assoc] using hit)]
  exact ⟨by simp [pc,BitVec.add_assoc],⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

end Discv5.Step.X86_64
