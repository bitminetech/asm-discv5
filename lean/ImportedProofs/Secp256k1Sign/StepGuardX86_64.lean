import ImportedProofs.Secp256k1Sign.StepBudgetX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def actionSize (s : Cpu) := s.mem.readSize .q s.regs.r14
def eventCount (s : Cpu) := s.mem.readSize .q (s.regs.rsp+8)

structure Kept (s t : Cpu) : Prop where
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  memory : t.mem = s.mem
  regs : t.regs = s.regs.set .rcx t.regs.rcx

theorem Kept.trans {s t u : Cpu} (st : Kept s t) (tu : Kept t u) : Kept s u := by
  refine ⟨tu.live,tu.direction.trans st.direction,tu.memory.trans st.memory,?_⟩
  rw [tu.regs,st.regs]
  rfl

theorem below (a b : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a < b) := by
  change (Flags.sub .q a b f).cf = _
  simp [Flags.sub,Flags.subCF,Value.uval,BitVec.lt_def]

theorem jump (s : Cpu) (base off delta a b : Val) (pc : s.rip + 6 = base + off)
    (dst : off + delta = 710) (live : s.ms = none) (target : canonical (base+710) = true)
    (cond : Cc.b.eval s.flags = decide (a < b)) :
    step ⟨.jcc .b delta,6⟩ s = s.setRip (base + if a < b then 710 else off) := by
  have hit : s.rip + BitVec.ofNat 64 6 + delta = base + 710 := by
    change s.rip + 6 + delta = _
    rw [pc,BitVec.add_assoc,dst]
  rw [step_jcc .b delta live (fun _ => hit.symm ▸ target),cond]
  by_cases h : a < b
  · rw [decide_eq_true h,if_pos h]
    exact congrArg s.setRip hit
  · rw [decide_eq_false h,if_neg h]
    exact congrArg s.setRip pc

def initial (s : Cpu) := {s with regs := s.regs.set .rax 1}

theorem header_read (s : Cpu) (live : s.ms = none) :
    execute (headerCode.take 2) s =
      {(initial s) with regs := (initial s).regs.set .rcx (actionSize s),rip := s.rip+8} := by
  change step ⟨.mov .q (.reg .rcx) (.mem (fromReg .r14 0)),3⟩
    (step ⟨.mov .d (.reg .rax) (.imm 1),5⟩ s) = _
  rw [step_mov_reg_imm _ _ _ live,step_mov_reg_mem _ _ _ (by exact live) rfl]
  simp [initial,actionSize,Value.writeView,Value.trunc,Ea.addr,Ea.offset,fromReg,Regs.get,
    Regs.set,BitVec.add_assoc]
  rfl

theorem slot_compare (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 8)),5⟩ s =
      {s with rip := s.rip + 5,flags := Flags.sub .q s.regs.rcx (eventCount s) s.flags} := by
  simp [step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,Cpu.getReg,
    Ea.addr,Ea.offset,fromReg,Regs.get,eventCount,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
    wellFormed2,Operand.locked,Operand.isMem]

theorem debit (s : Cpu) (base off amount delta : Val) (len : Nat)
    (pc : s.rip + BitVec.ofNat 64 len + 6 = base + off) (dst : off + delta = 710)
    (live : s.ms = none) (target : canonical (base+710) = true) :
    let t := execute [⟨.bin .sub .q (.reg .rcx) (.imm amount),len⟩,⟨.jcc .b delta,6⟩] s
    t.rip = base + (if s.regs.rcx < amount then 710 else off) ∧
    t.regs.rcx = s.regs.rcx - amount ∧ Kept s t := by
  change (let t := step ⟨.jcc .b delta,6⟩
              (step ⟨.bin .sub .q (.reg .rcx) (.imm amount),len⟩ s)
          t.rip = _ ∧ t.regs.rcx = _ ∧ Kept s t)
  rw [step_sub_reg_imm .q .rcx amount live]
  simp only [Cpu.getReg,Regs.get,Value.writeView_q,Value.trunc_q,Flags.subResult,Bool.false_eq_true,if_false]
  rw [jump _ base off delta s.regs.rcx amount _ dst _ target]
  · exact ⟨rfl,rfl,live,rfl,rfl,rfl⟩
  all_goals first | exact pc | exact live | exact below _ _ _

def shift : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 14),4⟩

theorem shift_effect (s : Cpu) (live : s.ms = none) :
    let t := step shift s
    t.rip = s.rip + 4 ∧ t.regs.rcx = s.regs.rcx >>> 14 ∧
      Kept s t ∧ t.oracle.cursor = s.oracle.cursor + 3 := by
  rw [shift,step_shift_reg_nonzero .shr .q .rcx 14 live (by decide)]
  refine ⟨rfl,?_,⟨live,rfl,rfl,rfl⟩,rfl⟩
  simp only [Cpu.getReg,Regs.get,Value.writeView_q,Value.trunc_q,Bool.false_eq_true,if_false]
  rfl

end Discv5.Step.X86_64
