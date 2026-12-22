import ImportedProofs.Discv5ENRDecode.X86Image
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86CallerFrame

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def arguments : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩]

def entry : List Instr := callerEnter 56 4 ++ arguments

structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 28#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 104#64
  input : t.regs.get .rbx = s.regs.get .rdi
  scratch : t.regs.get .rbp = s.regs.get .rsi
  output : t.regs.get .r12 = s.regs.get .rdx
  status : t.regs.get .rax = 1
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (execute entry s) := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 56 4
  have entered := entered_caller_state s 56 4
  have address : framed.rip = s.rip + 14#64 := entered.2.1
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 104#64 := by
    change (enteredCaller s 56 4).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have argumentsBefore (reg : GPR) (other : reg ≠ .rsp) :
      framed.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 56 4).regs.get reg = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have memory : framed.mem = pushedMemory s 6 := entered.2.2.2
  have running : framed.ms = none := entered.1.trans live
  change Entered s (execute arguments framed)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi running]
  rw [move_effect _ .rbp .rsi (by exact running)]
  rw [move_effect _ .r12 .rdx (by exact running)]
  rw [step_mov_reg_imm .d .rax 1 (by exact running)]
  constructor <;>
    simp (config := {decide := true}) [running, address, stack, argumentsBefore, memory,
      Value.writeView_q, Value.writeView, Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.ENRDecode.X86_64
