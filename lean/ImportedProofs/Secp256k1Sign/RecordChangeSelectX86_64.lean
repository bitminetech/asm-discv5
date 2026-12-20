import ImportedProofs.Secp256k1Sign.RecordChangeOpenX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 12000000
set_option maxRecDepth 36000

def kind (s : Cpu) := s.mem.readSize .q (s.regs.rbx + 8)
def compareEvent : Instr := ⟨.bin .cmp .q (.mem (fromReg .rbx 8)) (.imm 4),5⟩
def selectEvent : List Instr := [compareEvent,⟨.jcc .ne 14,2⟩]
def endpointArgs : List Instr :=
  [move .rdi .rbp,⟨.lea .q .rsi (fromReg .rbx 16),4⟩]
def entryArgs : List Instr :=
  [move .rdi .rbp,⟨.lea .q .rsi (fromReg .rbx 24),4⟩,
    ⟨.mov .q (.reg .rdx) (.mem (fromReg .rbx 16)),4⟩,⟨.lea .q .rcx (fromReg .rbx 48),4⟩,
    ⟨.mov .q (.reg .r8) (.mem (fromReg .rbx 40)),4⟩]

theorem select_decoded :
    [51,56].map decodeAt = selectEvent.map some ∧
    [58,61].map decodeAt = endpointArgs.map some ∧
    [72,75,79,83,87].map decodeAt = entryArgs.map some := by decide +kernel

def tested (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (kind s) 4 s.flags, rip := s.rip + 5}

theorem compare_effect (s : Cpu) (live : s.ms = none) : step compareEvent s = tested s := by
  simp [compareEvent,step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,
    Ea.addr,Ea.offset,fromReg,Regs.get,tested,kind,Cpu.setFlags,Cpu.setRip,Cpu.readMem,
    wellFormed2,Operand.locked,Operand.isMem]

theorem dispatch_effect (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (target : canonical (base + 72) = true) :
    let t := execute selectEvent s
    t.rip = base + (if kind s = 4#64 then 58 else 72) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs = s.regs ∧ t.flags.df = s.flags.df := by
  have cond : Cc.ne.eval (tested s).flags = decide (kind s ≠ 4#64) := by
    change (!(Value.trunc .q (Value.trunc .q (kind s - 4#64)) == 0#64)) = _
    simp only [Value.trunc_q]
    generalize kind s = v
    have eq : v - 4#64 = 0#64 ↔ v = 4#64 := by
      constructor
      · intro h
        simpa [h] using (BitVec.sub_add_cancel v 4#64).symm
      · intro h
        simp [h]
    apply Bool.eq_iff_iff.mpr
    simp [eq]
  have dst : (tested s).rip + BitVec.ofNat 64 2 + 14 = base + 72 := by
    simp [tested,pc,BitVec.add_assoc]
  simp only [execute,selectEvent,List.foldl_cons,List.foldl_nil]
  rw [compare_effect s live,step_jcc .ne 14 (by exact live) (fun _ => dst.symm ▸ target),cond]
  by_cases good : kind s = 4#64
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,rfl,live,rfl,rfl⟩
    change (tested s).rip + 2 = _
    simp [tested,pc,BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,rfl,live,rfl,rfl⟩

theorem endpoint_args (s : Cpu) (live : s.ms = none) :
    let t := execute endpointArgs s
    t.rip = s.rip + 7 ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧
    t.regs.rdi = s.regs.rbp ∧ t.regs.rsi = s.regs.rbx + 16 := by
  simp only [endpointArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbp live,step_lea .q .rsi _ (by exact live) rfl]
  simp [live,Ea.offset,fromReg,Value.writeView,Regs.get,Regs.set,BitVec.add_assoc]

theorem entry_args (s : Cpu) (live : s.ms = none) :
    let t := execute entryArgs s
    t.rip = s.rip + 19 ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧
    t.regs.rdi = s.regs.rbp ∧ t.regs.rsi = s.regs.rbx + 24 ∧
    t.regs.rdx = s.mem.readSize .q (s.regs.rbx + 16) ∧ t.regs.rcx = s.regs.rbx + 48 ∧
    t.regs.r8 = s.mem.readSize .q (s.regs.rbx + 40) := by
  simp only [entryArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbp live,step_lea .q .rsi _ (by exact live) rfl,
    step_mov_reg_mem .q .rdx _ (by exact live) rfl,step_lea .q .rcx _ (by exact live) rfl,
    step_mov_reg_mem .q .r8 _ (by exact live) rfl]
  simp [live,Ea.offset,Ea.addr,fromReg,Value.writeView,Regs.get,Regs.set,BitVec.add_assoc]

end Discv5.RecordChange.X86_64
