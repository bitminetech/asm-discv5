import ImportedProofs.Secp256k1Sign.DatagramStatusX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def resetArgs : List Instr :=
  [⟨.lea .q .rax (fromReg .r15 5472),7⟩,
   ⟨.mov .q (.mem (fromReg .rax 16)) (.imm 0),8⟩,
   ⟨.mov .q (.mem (fromReg .rax 0)) (.imm 1304),7⟩,
   ⟨.mov .q (.mem (fromReg .rax 8)) (.imm 24),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r15 168)),7⟩,
   move .rdi .r15]

def testFlag (v : Val) : List Instr :=
  [⟨.bin .cmp .q (.reg .rax) (.imm v),4⟩,⟨.jcc .ne 7,2⟩]

theorem message_decoded (l : LinkLayout) : block l .message = resetArgs ++ testFlag 0 := rfl

theorem challenge_decoded (l : LinkLayout) : block l .challenge = testFlag 1 := rfl

def emptyMessage (s : Cpu) :=
  let p := s.regs.get .r15
  ((s.mem.writeSize .q (p+5488) 0).writeSize .q (p+5472) 1304).writeSize .q (p+5480) 24

def flag (s : Cpu) := (emptyMessage s).readSize .q (s.regs.get .r15 + 168)

theorem reset_effect (s : Cpu) (ok : s.ms = none) :
    let t := execute resetArgs s
    t.rip = s.rip + 40 ∧ t.ms = none ∧ t.mem = emptyMessage s ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = s.regs.get .r15 ∧ t.regs.get .rax = flag s := by
  simp only [resetArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rax _ ok rfl,store_imm _ _ 0 _ (by exact ok) rfl,
    store_imm _ _ 1304 _ (by exact ok) rfl,store_imm _ _ 24 _ (by exact ok) rfl,
    step_mov_reg_mem .q .rax _ (by exact ok) rfl,move_effect _ .rdi .r15 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc,emptyMessage,flag]

theorem flag_effect (s : Cpu) (v : Val) (live : s.ms = none)
    (target : canonical (s.rip + 13) = true) :
    let t := execute (testFlag v) s
    t.rip = s.rip + (if s.regs.get .rax = v then 6 else 13) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.regs = s.regs ∧ t.flags.df = s.flags.df := by
  let u := {s with rip := s.rip + 4, flags := Flags.sub .q s.regs.rax v s.flags}
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.imm v),4⟩ s = u := by
    simp [step,Cpu.stopped,live,Cpu.readOperand,Value.trunc_q,Cpu.getReg,
      Regs.get,u,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.locked,Operand.isMem]
  have cond : Cc.ne.eval u.flags = decide (s.regs.get .rax ≠ v) := by
    change (!(Value.trunc .q (Value.trunc .q (s.regs.get .rax - v)) == 0#64)) = _
    have eq : s.regs.get .rax - v = 0#64 ↔ s.regs.get .rax = v := by
      constructor
      · intro h
        simpa [h] using (BitVec.sub_add_cancel (s.regs.get .rax) v).symm
      · intro h
        simp [h]
    apply Bool.eq_iff_iff.mpr
    simp [Value.trunc_q,eq]
  have dst : u.rip + BitVec.ofNat 64 2 + 7 = s.rip + 13 := by
    simp [u,BitVec.add_assoc]
  simp only [execute,testFlag,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc .ne 7 (by exact live) (fun _ => dst.symm ▸ target),cond]
  by_cases good : s.regs.get .rax = v
  · simp only [if_pos good,decide_eq_false (not_not.mpr good),Bool.false_eq_true,if_false]
    refine ⟨?_,rfl,live,rfl,rfl⟩
    change u.rip + 2 = _
    simp [u,BitVec.add_assoc]
  · simp only [if_neg good,decide_eq_true good,if_true]
    exact ⟨dst,rfl,live,rfl,rfl⟩

end Discv5.OnDatagram.X86_64
