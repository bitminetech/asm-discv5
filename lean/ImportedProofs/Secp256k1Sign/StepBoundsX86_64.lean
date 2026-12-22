import ImportedProofs.Secp256k1Sign.StepAlignmentX86_64
import Proofs.Discv5PacketEncodeX86_64Branch

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Discv5.PacketEncode.X86_64 (is_higher)

theorem branch_effect (s : Cpu) (base off delta : Val) (cc : Cc) (take : Prop) [Decidable take]
    (pc : s.rip + 6 = base+off) (dst : off + delta = 710)
    (live : s.ms = none) (target : canonical (base+710) = true)
    (cond : cc.eval s.flags = decide take) :
    step ⟨.jcc cc delta,6⟩ s = s.setRip (base + if take then 710 else off) := by
  have hit : s.rip + BitVec.ofNat 64 6 + delta = base + 710 := by
    change s.rip + 6 + delta = _
    rw [pc,BitVec.add_assoc,dst]
  rw [step_jcc cc delta live (fun _ => hit.symm ▸ target),cond]
  by_cases h : take
  · rw [decide_eq_true h,if_pos h]
    exact congrArg s.setRip hit
  · rw [decide_eq_false h,if_neg h]
    exact congrArg s.setRip pc

theorem alignment_effect (s : Cpu) (base : Val) (pc : s.rip = base+122)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let t := execute alignCode s
    t.rip = base + (if s.regs.rdx &&& 7 ≠ 0 then 710 else 131) ∧
    t.regs.rdx = s.regs.rdx ∧ t.regs.rcx = s.regs.rcx ∧ Preserved s t := by
  obtain ⟨ip,regs,mem,on,df,cond⟩ := mask_effect s live
  change (let t := step ⟨.jcc .ne 579,6⟩ (step maskTest s)
          t.rip = _ ∧ t.regs.rdx = _ ∧ t.regs.rcx = _ ∧ Preserved s t)
  rw [branch_effect _ base 131 579 .ne _ (by rw [ip,pc]; simp [BitVec.add_assoc]) rfl on target cond]
  refine ⟨rfl,congrArg Regs.rdx regs,congrArg Regs.rcx regs,on,mem,df,?_⟩
  simp only [Cpu.setRip,regs]
  rfl

theorem bound_effect (s : Cpu) (base : Val) (pc : s.rip = base+131)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let t := execute boundCode s
    t.rip = base + (if s.regs.rcx < s.regs.rdx then 710 else 140) ∧
    t.regs.rdx = s.regs.rdx ∧ Preserved s t := by
  let u := step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx),3⟩ s
  have cmp : u = {s with rip := s.rip+3, flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags} := by
    unfold u
    rw [step_cmp_reg_reg _ _ _ live]
    simp [Cpu.getReg,Regs.get]
  have ip : u.rip + 6 = base+140 := by
    rw [cmp]
    change s.rip + 3 + 6 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have on : u.ms = none := by rw [cmp]; exact live
  have cond : Cc.a.eval u.flags = decide (s.regs.rcx < s.regs.rdx) := by
    rw [cmp]
    exact is_higher _ _ _
  change (let t := step ⟨.jcc .a 570,6⟩ u
          t.rip = _ ∧ t.regs.rdx = _ ∧ Preserved s t)
  rw [branch_effect u base 140 570 .a _ ip rfl on target cond,cmp]
  exact ⟨rfl,rfl,live,rfl,rfl,rfl⟩

theorem kind_effect (s : Cpu) (base : Val) (pc : s.rip = base+140) (live : s.ms = none) :
    let t := execute kindCode s
    t.rip = base+144 ∧ t.regs.rcx = kindWord s ∧ t.regs.rdx = s.regs.rdx ∧ Preserved s t := by
  simp only [kindCode,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  refine ⟨?_,?_,rfl,live,rfl,rfl,rfl⟩
  · simp [pc,BitVec.add_assoc]
  · simp [kindWord,position,Regs.get,Regs.set,Ea.addr,Ea.offset,fromReg]

end Discv5.Step.X86_64
