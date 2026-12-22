import ImportedProofs.Secp256k1Sign.StepClockCodeX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def sample (s : Cpu) := s.mem.readSize .q s.regs.rbp
def prior (s : Cpu) := s.mem.readSize .q (s.regs.rbx+152)
def now (s : Cpu) := if prior s ≤ sample s then sample s else prior s

theorem select_time {s : Cpu} (live : s.ms = none) :
    step ⟨.cmov .b .q .rax (.reg .rcx),4⟩ s =
      {s with
       regs := s.regs.set .rax (if Cc.b.eval s.flags then s.regs.get .rcx else s.regs.get .rax),
       rip := s.rip + 4#64} := by
  simp [step,Cpu.stopped,live,Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.readOperand,Value.trunc_q,Value.writeView_q]

private theorem choose (a b : Val) (flags : Flags) :
    (if Cc.b.eval (Flags.sub .q a b flags) then b else a) =
    (if b ≤ a then a else b) := by
  rw [below]
  by_cases h : b ≤ a
  · simp [h,BitVec.not_lt.mpr h]
  · simp [h,show a < b from (by bv_omega)]

private theorem cmp_time (s : Cpu) (live : s.ms = none) :
    execute [⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩,⟨.cmov .b .q .rax (.reg .rcx),4⟩] s =
      {s with
       regs := s.regs.set .rax (if s.regs.rcx ≤ s.regs.rax then s.regs.rax else s.regs.rcx),
       rip := s.rip + 7#64, flags := Flags.sub .q s.regs.rax s.regs.rcx s.flags} := by
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_reg .q .rax .rcx live,select_time (by exact live)]
  simp only [Cpu.getReg,Value.trunc_q,Bool.false_eq_true,↓reduceIte,choose,BitVec.add_assoc]
  rfl

theorem time_effect (s : Cpu) (base : Word) (pc : s.rip = base+537) (live : s.ms = none) :
    let t := execute clockTest s
    t.rip = base+555 ∧ t.regs.rax = now s ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
      t.mem = s.mem ∧ t.regs = (s.regs.set .rcx (prior s)).set .rax (now s) := by
  rw [show clockTest = clockTest.take 2 ++ clockTest.drop 2 from (List.take_append_drop 2 _).symm,
    execute_append]
  simp only [clockTest,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero]
  rw [cmp_time _ (by
    simp only [execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_reg_mem .q .rcx _ (by exact live) rfl]
    exact live)]
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_reg_mem .q .rcx _ (by exact live) rfl]
  simp [now,prior,sample,Regs.get,Regs.set,Ea.addr,Ea.offset,fromReg,Value.writeView_q,
    BitVec.add_assoc,pc,live]
  rfl

end Discv5.Step.X86_64
