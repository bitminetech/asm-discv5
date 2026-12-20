import ImportedProofs.Secp256k1Sign.RecordCopiesX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 46000
set_option maxHeartbeats 21000000

variable {s : Cpu} {base : Val} {n : Nat}

def digestArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 1408),8⟩,
   move .rsi .rax,
   ⟨.bin .sub .q (.reg .rsi) (.reg .rdi),3⟩,
   ⟨.lea .q .rdx (fromReg .rsp 1776),8⟩,
   ⟨.mov .d (.reg .rcx) (.imm 1),5⟩]

theorem digest_args (live : s.ms = none)
    (cursor : s.regs.rax = s.regs.rsp + 1408 + BitVec.ofNat 64 n) :
    let t := execute digestArgs s
    t.rip = s.rip + 27 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.flags.df = s.flags.df ∧
    t.regs.rdi = s.regs.rsp + 1408 ∧ t.regs.rsi = BitVec.ofNat 64 n ∧
    t.regs.rdx = s.regs.rsp + 1776 ∧ t.regs.rcx = 1 := by
  have sub : s.regs.rax - (s.regs.rsp + 1408) = BitVec.ofNat 64 n := by rw [cursor];bv_omega
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp only [digestArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl,
    move_effect _ .rsi .rax (by exact live),
    step_sub_reg_reg .q .rsi .rdi (by exact live),
    step_lea .q .rdx _ (by exact live) rfl,
    step_mov_reg_imm .d .rcx 1 (by exact live)]
  simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc,Cpu.getReg,Flags.subResult,Value.trunc,Size.mask,mask]
  exact ⟨rfl,sub⟩

theorem digest_call (l : LinkLayout) (pc : s.rip = base + 155) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l .digest)) = true)
    (cursor : s.regs.rax = s.regs.rsp + 1408 + BitVec.ofNat 64 n) :
    execute (digestArgs ++ [branch .digest l]) s = enter .digest l base (execute digestArgs s) := by
  have a := digest_args live cursor
  simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply enter_effect _ _ _ _ a.2.1 _ target
  rw [a.1,pc]
  simp [BitVec.add_assoc,site]

theorem digest_events (s : Cpu) (l : LinkLayout) (live : s.ms = none) :
    parentTrace (digestArgs ++ [branch .digest l]) s =
      [(s.rip,⟨.lea .q .rdi (fromReg .rsp 1408),8⟩,[]),
       (s.rip + 8,move .rsi .rax,[]),
       (s.rip + 8 + 3,⟨.bin .sub .q (.reg .rsi) (.reg .rdi),3⟩,[]),
       (s.rip + 8 + 3 + 3,⟨.lea .q .rdx (fromReg .rsp 1776),8⟩,[]),
       (s.rip + 8 + 3 + 3 + 8,⟨.mov .d (.reg .rcx) (.imm 1),5⟩,[]),
       (s.rip + 8 + 3 + 3 + 8 + 5,branch .digest l,[⟨true,s.regs.rsp - 8#64,8⟩])] := by
  simp only [digestArgs,List.cons_append,List.nil_append,parentTrace]
  rw [step_lea .q .rdi _ live rfl,
    move_effect _ .rsi .rax (by exact live),
    step_sub_reg_reg .q .rsi .rdi (by exact live),
    step_lea .q .rdx _ (by exact live) rfl,
    step_mov_reg_imm .d .rcx 1 (by exact live)]
  rfl

def signArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 0),3⟩,
   ⟨.lea .q .rsi (fromReg .rsp 1776),8⟩,
   ⟨.lea .q .rdx (fromReg .rsp 1712),8⟩]

theorem sign_args (live : s.ms = none) :
    let t := execute signArgs s
    t.rip = s.rip + 19 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.flags.df = s.flags.df ∧
    t.regs.rdi = s.regs.rbx ∧ t.regs.rsi = s.regs.rsp + 1776 ∧ t.regs.rdx = s.regs.rsp + 1712 := by
  simp only [signArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl,
    step_lea .q .rsi _ (by exact live) rfl,
    step_lea .q .rdx _ (by exact live) rfl]
  simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc]

theorem sign_call (l : LinkLayout) (pc : s.rip = base + 187) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l .sign)) = true) :
    execute (signArgs ++ [branch .sign l]) s = enter .sign l base (execute signArgs s) := by
  have a := sign_args live
  simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply enter_effect _ _ _ _ a.2.1 _ target
  rw [a.1,pc]
  simp [BitVec.add_assoc,site]

theorem sign_events (s : Cpu) (l : LinkLayout) (live : s.ms = none) :
    parentTrace (signArgs ++ [branch .sign l]) s =
      [(s.rip,⟨.lea .q .rdi (fromReg .rbx 0),3⟩,[]),
       (s.rip + 3,⟨.lea .q .rsi (fromReg .rsp 1776),8⟩,[]),
       (s.rip + 3 + 8,⟨.lea .q .rdx (fromReg .rsp 1712),8⟩,[]),
       (s.rip + 3 + 8 + 8,branch .sign l,[⟨true,s.regs.rsp - 8#64,8⟩])] := by
  simp only [signArgs,List.cons_append,List.nil_append,parentTrace]
  rw [step_lea .q .rdi _ live rfl,
    step_lea .q .rsi _ (by exact live) rfl,
    step_lea .q .rdx _ (by exact live) rfl]
  rfl

def signatureArgs : List Instr :=
  [move .rdi .rax,
   ⟨.lea .q .rsi (fromReg .rsp 1712),8⟩,
   ⟨.mov .d (.reg .rdx) (.imm 64),5⟩]

theorem signature_args (live : s.ms = none) :
    let t := execute signatureArgs s
    t.rip = s.rip + 16 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.flags.df = s.flags.df ∧
    t.regs.rdi = s.regs.rax ∧ t.regs.rsi = s.regs.rsp + 1712 ∧ t.regs.rdx = 64 := by
  simp only [signatureArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rax live,
    step_lea .q .rsi _ (by exact live) rfl,
    step_mov_reg_imm .d .rdx 64 (by exact live)]
  simp [live,Regs.set,Regs.get,Ea.offset,fromReg,Value.writeView,BitVec.add_assoc]
  rfl

theorem signature_call (l : LinkLayout) (pc : s.rip = base + 247) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l .signature)) = true) :
    execute (signatureArgs ++ [branch .signature l]) s = enter .signature l base (execute signatureArgs s) := by
  have a := signature_args live
  simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
  apply enter_effect _ _ _ _ a.2.1 _ target
  rw [a.1,pc]
  simp [BitVec.add_assoc,site]

theorem signature_events (s : Cpu) (l : LinkLayout) (live : s.ms = none) :
    parentTrace (signatureArgs ++ [branch .signature l]) s =
      [(s.rip,move .rdi .rax,[]),
       (s.rip + 3,⟨.lea .q .rsi (fromReg .rsp 1712),8⟩,[]),
       (s.rip + 3 + 8,⟨.mov .d (.reg .rdx) (.imm 64),5⟩,[]),
       (s.rip + 3 + 8 + 5,branch .signature l,[⟨true,s.regs.rsp - 8#64,8⟩])] := by
  simp only [signatureArgs,List.cons_append,List.nil_append,parentTrace]
  rw [move_effect _ .rdi .rax live,
    step_lea .q .rsi _ (by exact live) rfl,
    step_mov_reg_imm .d .rdx 64 (by exact live)]
  rfl

theorem crypto_decode (l : LinkLayout) :
    [155,163,166,169,177,187,190,198,247,250,258].map (decodeAt l) =
      (digestArgs ++ signArgs ++ signatureArgs).map some := by
  cases l <;> decide +kernel

end Discv5.RecordBuild.X86_64
