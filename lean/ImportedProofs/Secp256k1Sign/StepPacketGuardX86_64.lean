import ImportedProofs.Secp256k1Sign.StepGuardCodeX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 3000
set_option maxHeartbeats 550000

structure Frame (s t : Cpu) : Prop where
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  memory : t.mem = s.mem
  stack : t.regs.rsp = s.regs.rsp
  node : t.regs.rbx = s.regs.rbx
  tick : t.regs.rbp = s.regs.rbp
  events : t.regs.r12 = s.regs.r12
  scratch : t.regs.r13 = s.regs.r13
  actions : t.regs.r14 = s.regs.r14
  cursor : t.regs.r15 = s.regs.r15

structure Guarded (s t : Cpu) : Prop extends Frame s t where
  size : t.regs.rdx = s.regs.rdx
  status : t.regs.rax = s.regs.rax

theorem Guarded.trans {s t u : Cpu} (h : Guarded s t) (k : Guarded t u) : Guarded s u :=
  ⟨⟨k.live,k.direction.trans h.direction,k.memory.trans h.memory,k.stack.trans h.stack,
    k.node.trans h.node,k.tick.trans h.tick,k.events.trans h.events,k.scratch.trans h.scratch,
    k.actions.trans h.actions,k.cursor.trans h.cursor⟩,k.size.trans h.size,k.status.trans h.status⟩

theorem guard_branch (s : Cpu) (base next delta dst : Val) (len : Nat) (cc : Cc)
    (take : Prop) [Decidable take] (pc : s.rip + BitVec.ofNat 64 len = base+next)
    (jump : next+delta = dst) (live : s.ms = none) (hit : canonical (base+dst) = true)
    (cond : cc.eval s.flags = decide take) :
    step ⟨.jcc cc delta,len⟩ s = s.setRip (base + if take then dst else next) := by
  have addr : s.rip + BitVec.ofNat 64 len + delta = base + dst := by
    rw [pc,BitVec.add_assoc,jump]
  rw [step_jcc cc delta live (fun _ => addr.symm ▸ hit),cond]
  by_cases h : take
  · rw [decide_eq_true h,if_pos h]
    exact congrArg s.setRip addr
  · rw [decide_eq_false h,if_neg h]
    exact congrArg s.setRip pc

theorem packetCap_effect (s : Cpu) (base : Word) (pc : s.rip = base+160)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute packetCap s
    t.rip = base+(if 1280 < s.mem.readSize .q (position s+48) then 710 else 177) ∧
    t.regs.r8 = s.mem.readSize .q (position s+48) ∧ Guarded s t := by
  simp only [packetCap,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 177 533 710 6 .a (1280 < s.mem.readSize .q (position s+48))
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,Ea.addr,position,
        Discv5.PacketEncode.X86_64.is_higher])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get,Ea.addr,position]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def packetFitShift (delta : Word) : List Instr :=
  [⟨.lea .q .r9 (fromReg .rdx delta),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9),3⟩,
   ⟨.jcc .a 520,6⟩]

theorem packetFitShift_effect (delta : Word) (s : Cpu) (base : Word) (pc : s.rip = base+177)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute (packetFitShift delta) s
    t.rip = base+(if s.regs.rdx + delta < s.regs.r8 then 710 else 190) ∧
    Guarded s t := by
  simp only [packetFitShift,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ _ _ (by exact live) rfl,
    step_cmp_reg_reg _ _ _ (by exact live)]
  rw [guard_branch _ base 190 520 710 6 .a (s.regs.rdx + delta < s.regs.r8)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,
        Discv5.PacketEncode.X86_64.is_higher])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem packetFit_effect (s : Cpu) (base : Word) (pc : s.rip = base+177)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute packetFit s
    t.rip = base+(if s.regs.rdx + (-56) < s.regs.r8 then 710 else 190) ∧
    Guarded s t :=
  packetFitShift_effect (-56) s base pc live hit

theorem packetV4_effect (s : Cpu) (base : Word) (pc : s.rip = base+190)
    (live : s.ms = none) (hit : canonical (base+478) = true) :
    let t := execute packetV4 s
    t.rip = base+(if s.mem.readSize .q (position s+24) = 4 then 478 else 204) ∧
    t.regs.r8 = s.mem.readSize .q (position s+24) ∧ Guarded s t := by
  simp only [packetV4,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 204 274 478 6 .e (s.mem.readSize .q (position s+24) = 4)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,Regs.set,Ea.offset,fromReg,Ea.addr,position,
        Discv5.PacketEncode.X86_64.is_equal])]
  simp [Cpu.setRip,Regs.set,Ea.offset,fromReg,Regs.get,Ea.addr,position]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem packetV6_effect (s : Cpu) (base : Word) (pc : s.rip = base+204)
    (live : s.ms = none) (hit : canonical (base+478) = true) :
    let t := execute packetV6 s
    t.rip = base+(if s.regs.r8 = 6 then 478 else 214) ∧
    Guarded s t := by
  simp only [packetV6,execute,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_imm _ _ _ (by exact live)]
  rw [guard_branch _ base 214 264 478 6 .e (s.regs.r8 = 6)
    (by simp [pc,BitVec.add_assoc]) rfl (by exact live) hit (by
      simp [Cpu.getReg,Regs.get,
        Discv5.PacketEncode.X86_64.is_equal])]
  simp [Cpu.setRip]
  exact ⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem rejectFamily_effect (s : Cpu) (base : Word) (pc : s.rip = base+214)
    (live : s.ms = none) (hit : canonical (base+710) = true) :
    let t := execute rejectFamily s
    t.rip = base+710 ∧
    Guarded s t := by
  simp only [rejectFamily,execute,List.foldl_cons,List.foldl_nil]
  rw [step_jmp_rel _ live (by simpa [pc,BitVec.add_assoc] using hit)]
  exact ⟨by simp [pc,BitVec.add_assoc],⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

end Discv5.Step.X86_64
