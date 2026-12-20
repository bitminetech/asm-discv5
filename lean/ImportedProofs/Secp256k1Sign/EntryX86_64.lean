import ImportedProofs.Secp256k1Sign.StatusX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def arguments : List Instr :=
  [move .rbx .rdi, move .r12 .rsi, move .r13 .rdx,
   move .r14 .rcx, move .r15 .r8, move .rdi .rsp,
   ⟨.lea .q .rsi {ripRel := true, disp := -0x222}, 7⟩,
   ⟨.mov .d (.reg .rdx) (.imm 27), 5⟩]

def entry : List Instr := callerEnter 200 7 ++ arguments

theorem entry_decode (layout : LinkLayout) :
    ((offsets.take 15).map (decodeAt layout)) = entry.map some := by
  cases layout <;> decide +kernel

structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x2f#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 248#64
  key : t.regs.get .rbx = s.regs.get .rdi
  challenge : t.regs.get .r12 = s.regs.get .rsi
  ephemeral : t.regs.get .r13 = s.regs.get .rdx
  destination : t.regs.get .r14 = s.regs.get .rcx
  output : t.regs.get .r15 = s.regs.get .r8
  payload : t.regs.get .rdi = s.regs.get .rsp - 248#64
  domain : t.regs.get .rsi = s.rip - 0x1f8#64
  count : t.regs.get .rdx = 27
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (execute entry s) := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 200 7
  have entered := entered_caller_state s 200 7
  have address : framed.rip = s.rip + 17#64 := entered.2.1
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 248#64 := by
    change (enteredCaller s 200 7).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have argumentsBefore (reg : GPR) (other : reg ≠ .rsp) :
      framed.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 200 7).regs.get reg = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have memory : framed.mem = pushedMemory s 6 := entered.2.2.2
  have running : framed.ms = none := entered.1.trans live
  change Entered s (execute arguments framed)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi running]
  rw [move_effect _ .r12 .rsi (by exact running)]
  rw [move_effect _ .r13 .rdx (by exact running)]
  rw [move_effect _ .r14 .rcx (by exact running)]
  rw [move_effect _ .r15 .r8 (by exact running)]
  rw [move_effect _ .rdi .rsp (by exact running)]
  rw [step_lea .q .rsi _ (by exact running) rfl]
  rw [step_mov_reg_imm .d .rdx 27 (by exact running)]
  constructor <;>
    simp (config := {decide := true}) [running, address, stack, argumentsBefore, memory, Ea.offset,
      Value.writeView_q, Value.writeView, Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.IDSign.X86_64
