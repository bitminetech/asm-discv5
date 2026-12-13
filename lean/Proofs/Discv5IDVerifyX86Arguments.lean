import Proofs.Discv5IDVerifyX86Entry

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

inductive PayloadPart where
  | challenge
  | ephemeral
  | destination

def PayloadPart.setupOffset : PayloadPart → Nat
  | .challenge => 0x3b
  | .ephemeral => 0x4b
  | .destination => 0x5b

def PayloadPart.sourceReg : PayloadPart → GPR
  | .challenge => .r12
  | .ephemeral => .r13
  | .destination => .r14

def PayloadPart.size : PayloadPart → Nat
  | .challenge => 63
  | .ephemeral => 33
  | .destination => 32

def copySetup (part : PayloadPart) : List Instr :=
  [move .rdi .rax, move .rsi part.sourceReg,
   ⟨.mov .d (.reg .rdx) (.imm (BitVec.ofNat 64 part.size)), 5⟩]

def digestSetup : List Instr :=
  [move .rdi .rsp, ⟨.mov .d (.reg .rsi) (.imm 155), 5⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 160}, 8⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]

def verifySetup : List Instr :=
  [move .rdi .rbx,
   ⟨.lea .q .rsi {base := some .rsp, disp := 160}, 8⟩,
   ⟨.lea .q .rdx {base := some .rbp, disp := 96}, 4⟩,
   move .rcx .r15]

theorem copy_setup_decodes (layout : LinkLayout) (part : PayloadPart) :
    ([part.setupOffset, part.setupOffset + 3, part.setupOffset + 6].map (decodeAt layout)) =
      (copySetup part).map some := by
  cases layout <;> cases part <;> decide +kernel

theorem digest_setup_decodes (layout : LinkLayout) :
    [0x6b, 0x6e, 0x73, 0x7b].map (decodeAt layout) = digestSetup.map some := by
  cases layout <;> decide +kernel

theorem verify_setup_decodes (layout : LinkLayout) :
    [0x82, 0x85, 0x8d, 0x91].map (decodeAt layout) = verifySetup.map some := by
  cases layout <;> decide +kernel

structure CopyArguments (part : PayloadPart) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 11#64
  destination : t.regs.get .rdi = s.regs.get .rax
  source : t.regs.get .rsi = s.regs.get part.sourceReg
  size : t.regs.get .rdx = BitVec.ofNat 64 part.size
  retained : ∀ reg, reg ≠ .rdi → reg ≠ .rsi → reg ≠ .rdx → t.regs.get reg = s.regs.get reg
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 12000 in
theorem copy_setup_effect (part : PayloadPart) (s : Cpu) (live : s.ms = none) :
    CopyArguments part s (execute (copySetup part) s) := by
  cases part <;>
    simp only [copySetup, PayloadPart.sourceReg, PayloadPart.size, execute, List.foldl_cons, List.foldl_nil]
  all_goals
    rw [move_effect _ .rdi .rax live, move_effect _ .rsi _ (by exact live)]
    rw [step_mov_reg_imm .d .rdx _ (by exact live)]
    constructor <;> simp (config := {decide := true})
      [live, PayloadPart.sourceReg, PayloadPart.size, Value.writeView, Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
    intros
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm ‹_›), Regs.get_set_ne _ _ _ _ (Ne.symm ‹_›),
      Regs.get_set_ne _ _ _ _ (Ne.symm ‹_›)]

structure DigestArguments (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 18#64
  source : t.regs.get .rdi = s.regs.get .rsp
  size : t.regs.get .rsi = 155#64
  destination : t.regs.get .rdx = s.regs.get .rsp + 160#64
  selector : t.regs.get .rcx = 0#64
  retained : ∀ reg, reg ≠ .rdi → reg ≠ .rsi → reg ≠ .rdx → reg ≠ .rcx → t.regs.get reg = s.regs.get reg
  memory : t.mem = s.mem
  live : t.ms = none

structure VerifyArguments (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 18#64
  key : t.regs.get .rdi = s.regs.get .rbx
  hash : t.regs.get .rsi = s.regs.get .rsp + 160#64
  signature : t.regs.get .rdx = s.regs.get .rbp + 96#64
  output : t.regs.get .rcx = s.regs.get .r15
  retained : ∀ reg, reg ≠ .rdi → reg ≠ .rsi → reg ≠ .rdx → reg ≠ .rcx → t.regs.get reg = s.regs.get reg
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 12000 in
theorem verify_setup_effect (s : Cpu) (live : s.ms = none) :
    VerifyArguments s (execute verifySetup s) := by
  simp only [verifySetup, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rbx live, step_lea .q .rsi _ (by exact live) rfl,
    step_lea .q .rdx _ (by exact live) rfl, move_effect _ .rcx .r15 (by exact live)]
  constructor <;> simp (config := {decide := true}) [Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]
  intros
  repeat rw [Regs.get_set_ne _ _ _ _ (Ne.symm ‹_›)]

set_option maxRecDepth 12000 in
theorem digest_setup_effect (s : Cpu) (live : s.ms = none) :
    DigestArguments s (execute digestSetup s) := by
  simp only [digestSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rsp live, step_mov_reg_imm .d .rsi 155 (by exact live),
    step_lea .q .rdx _ (by exact live) rfl]
  constructor <;> simp (config := {decide := true}) [step, Cpu.stopped, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Ea.offset,
    Value.writeView, Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]
  intros
  repeat rw [Regs.get_set_ne _ _ _ _ (Ne.symm ‹_›)]

end Discv5.IDVerify.X86_64
