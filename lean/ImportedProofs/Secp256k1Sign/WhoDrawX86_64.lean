import ImportedProofs.Secp256k1Sign.WhoMatchX86_64
import ImportedProofs.Secp256k1Sign.WhoRandomX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

def drawArgs : Sample → List Instr
  | .key => [⟨.mov .q (.reg .rbp) (.mem (fromReg .r15 8)),4⟩,
     ⟨.lea .q .r14 (fromReg .r15 688),7⟩,
     move .rdi .rbp,
     ⟨.lea .q .rsi (fromReg .r15 13096),7⟩,
     ⟨.mov .d (.reg .rdx) (.imm 32),5⟩]
  | .iv => [move .r13 .rax,
     ⟨.mov .q (.mem (fromReg .r13 104)) (.imm 1),8⟩,
     ⟨.mov .q (.mem (fromReg .r12 32)) (.imm 2),9⟩,
     move .rdi .rbp,
     ⟨.lea .q .rsi (fromReg .r12 0),4⟩,
     ⟨.mov .d (.reg .rdx) (.imm 16),5⟩]
  | .suffix => [move .rdi .rbp,
     ⟨.lea .q .rsi (fromReg .r12 20),5⟩,
     ⟨.mov .d (.reg .rdx) (.imm 8),5⟩]

def publicArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 13096),7⟩,
     ⟨.lea .q .rsi (fromReg .r15 13128),7⟩]

theorem draw_decoded (l : LinkLayout) (d : Sample) :
    block l (.args d.edge) = drawArgs d := by cases d <;> rfl

theorem public_decoded (l : LinkLayout) : block l (.args .publicKey) = publicArgs := rfl

theorem draw_key (s : Cpu) (ok : s.ms = none) :
    let t := execute (drawArgs .key) s
    t.rip = s.rip + 26 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.mem.readSize .q (s.regs.get .r15 + 8) ∧
    t.regs.get .r14 = s.regs.get .r15 + 688 ∧ t.regs.get .rdi = t.regs.get .rbp ∧
    t.regs.get .rsi = s.regs.get .r15 + 13096 ∧ t.regs.get .rdx = 32 := by
  simp only [drawArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rbp _ ok rfl,step_lea .q .r14 _ (by exact ok) rfl,
    move_effect _ .rdi .rbp (by exact ok),step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 32 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

theorem public_key (s : Cpu) (ok : s.ms = none) :
    let t := execute publicArgs s
    t.rip = s.rip + 14 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .rdi = s.regs.get .r15 + 13096 ∧ t.regs.get .rsi = s.regs.get .r15 + 13128 := by
  simp only [publicArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,step_lea .q .rsi _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

private theorem store_imm (s : Cpu) (a : Ea) (v : Val) (len : Nat) (live : s.ms = none)
    (lock : a.lock = false) :
    step ⟨.mov .q (.mem a) (.imm v),len⟩ s =
      {s with rip := s.rip + BitVec.ofNat 64 len, mem := s.mem.writeSize .q (a.addr s (s.rip + BitVec.ofNat 64 len)) v} := by
  simp [step,live,lock,Cpu.readOperand,Cpu.writeOperand,Cpu.stopped,wellFormed2,Operand.isMem,Cpu.writeMem,Cpu.setRip]

theorem draw_iv (s : Cpu) (ok : s.ms = none) :
    let t := execute (drawArgs .iv) s
    t.rip = s.rip + 32 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .rax ∧
    t.mem = ((s.mem.writeSize .q (s.regs.get .rax + 104) 1).writeSize .q (s.regs.get .r12 + 32) 2) ∧
    t.regs.get .rdi = s.regs.get .rbp ∧ t.regs.get .rsi = s.regs.get .r12 ∧ t.regs.get .rdx = 16 := by
  simp only [drawArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .r13 .rax ok,store_imm _ _ 1 _ (by exact ok) rfl,
    store_imm _ _ 2 _ (by exact ok) rfl,move_effect _ .rdi .rbp (by exact ok),
    step_lea .q .rsi _ (by exact ok) rfl,step_mov_reg_imm .d .rdx 16 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

theorem draw_suffix (s : Cpu) (ok : s.ms = none) :
    let t := execute (drawArgs .suffix) s
    t.rip = s.rip + 13 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .rbp ∧ t.regs.get .rsi = s.regs.get .r12 + 20 ∧ t.regs.get .rdx = 8 := by
  simp only [drawArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbp ok,step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 8 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
