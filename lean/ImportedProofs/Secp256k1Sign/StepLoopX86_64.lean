import ImportedProofs.Secp256k1Sign.StepQueueFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def loopCode : List Instr :=
  [⟨.bin .cmp .q (.reg .r15) (.mem (fromReg .rsp 0)),4⟩,⟨.jcc .ae 76,2⟩]

set_option maxHeartbeats 30000000 in
theorem loop_decoded (l : LinkLayout) : Matches l ([610,614].zip loopCode) := by
  have all : ([610,614].zip loopCode).all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

theorem loop_fragment (l : LinkLayout) {s : Cpu} {base : Word} (pc : s.rip = base+610) :
    Fragment l base s loopCode :=
  .atOffset 610 _ ((loop_decoded l).slice 0 _ _ rfl) (by decide +kernel) pc

theorem loop_effect (s : Cpu) (base : Val) (pc : s.rip = base + 610) (live : s.ms = none)
    (target : canonical (base+692) = true) :
    let t := execute loopCode s
    t.rip = base + (if limit s ≤ s.regs.r15 then 692 else 616) ∧
    t.ms = none ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ t.regs = s.regs := by
  let v := {s with rip := s.rip + 4, flags := Flags.sub .q s.regs.r15 (limit s) s.flags}
  have cmp : step ⟨.bin .cmp .q (.reg .r15) (.mem (fromReg .rsp 0)),4⟩ s = v := by
    simp [step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,Cpu.getReg,
      Ea.addr,Ea.offset,fromReg,Regs.get,v,limit,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
      wellFormed2,Operand.locked,Operand.isMem]
  have dest : v.rip + BitVec.ofNat 64 2 + 76 = base + 692 := by
    change s.rip + 4 + 2 + 76 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have test : Cc.ae.eval v.flags = decide (limit s ≤ s.regs.r15) := by
    change (!Cc.b.eval (Flags.sub .q s.regs.r15 (limit s) s.flags)) = _
    rw [below]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      BitVec.lt_def,BitVec.le_def,Nat.not_lt]
  simp only [loopCode,execute,List.foldl_cons,List.foldl_nil,cmp]
  rw [step_jcc .ae 76 (show v.ms = none from live) (fun _ => dest.symm ▸ target),test]
  by_cases h : limit s ≤ s.regs.r15
  · rw [decide_eq_true h,if_pos h]
    exact ⟨dest,live,rfl,rfl,rfl⟩
  · rw [decide_eq_false h,if_neg h]
    refine ⟨?_,live,rfl,rfl,rfl⟩
    change s.rip + 4 + 2 = _
    rw [pc]
    simp [BitVec.add_assoc]

end Discv5.Step.X86_64
