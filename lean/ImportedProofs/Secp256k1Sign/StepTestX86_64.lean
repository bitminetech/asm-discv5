import ImportedProofs.Secp256k1Sign.StepGateX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def checking (s : Cpu) := {s with regs := s.regs.set .rax 3}

theorem gate_effect (s : Cpu) (base : Val) (pc : s.rip = base + 77) (live : s.ms = none)
    (target : canonical (base+491) = true) :
    let t := execute gateCode s
    t.rip = base + (if limit s ≤ s.regs.r15 then 491 else 92) ∧
    t.ms = none ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ t.regs = (checking s).regs := by
  let u := {(checking s) with rip := s.rip + 5}
  let v := {u with rip := u.rip + 4,flags := Flags.sub .q s.regs.r15 (limit s) u.flags}
  have mov : step ⟨.mov .d (.reg .rax) (.imm 3),5⟩ s = u := by
    rw [step_mov_reg_imm .d .rax 3 live]
    rfl
  have cmp : step ⟨.bin .cmp .q (.reg .r15) (.mem (fromReg .rsp 0)),4⟩ u = v := by
    simp [step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,Cpu.getReg,
      Ea.addr,Ea.offset,fromReg,Regs.get,Regs.set,v,u,checking,limit,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
      wellFormed2,Operand.locked,Operand.isMem]
  have dest : v.rip + BitVec.ofNat 64 6 + 399 = base + 491 := by
    change s.rip + 5 + 4 + 6 + 399 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have test : Cc.ae.eval v.flags = decide (limit s ≤ s.regs.r15) := by
    change (!Cc.b.eval (Flags.sub .q s.regs.r15 (limit s) u.flags)) = _
    rw [below]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      BitVec.lt_def,BitVec.le_def,Nat.not_lt]
  simp only [gateCode,execute,List.foldl_cons,List.foldl_nil,mov,cmp]
  rw [step_jcc .ae 399 (show v.ms = none from live) (fun _ => dest.symm ▸ target),test]
  by_cases h : limit s ≤ s.regs.r15
  · rw [decide_eq_true h,if_pos h]
    exact ⟨dest,live,rfl,rfl,rfl⟩
  · rw [decide_eq_false h,if_neg h]
    refine ⟨?_,live,rfl,rfl,rfl⟩
    change s.rip + 5 + 4 + 6 = _
    rw [pc]
    simp [BitVec.add_assoc]

end Discv5.Step.X86_64
