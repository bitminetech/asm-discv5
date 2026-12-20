import ImportedProofs.Secp256k1Sign.RecordCallX86_64

namespace Discv5.RecordBuild.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.ChaCha20.X86_64 (fromReg)

def arguments : List Instr :=
  [move .rbx .rdi, move .rdi .rsp, ⟨.mov .q (.reg .rsi) (.mem (fromReg .rbx 104)), 4⟩]

def entry : List Instr := callerEnter 2120 7 ++ arguments

theorem entry_decode (layout : LinkLayout) :
    ((offsets.take 10).map (decodeAt layout)) = entry.map some := by
  cases layout <;> decide +kernel

structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 27#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 2168#64
  state : t.regs.get .rbx = s.regs.get .rdi
  payload : t.regs.get .rdi = t.regs.get .rsp
  sequence : t.regs.get .rsi = t.mem.readSize .q (s.regs.get .rdi + 104#64)
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (execute entry s) := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 2120 7
  have entered := entered_caller_state s 2120 7
  have address : framed.rip = s.rip + 17#64 := entered.2.1
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 2168#64 := by
    change (enteredCaller s 2120 7).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have argumentsBefore (reg : GPR) (other : reg ≠ .rsp) :
      framed.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 2120 7).regs.get reg = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have memory : framed.mem = pushedMemory s 6 := entered.2.2.2
  have running : framed.ms = none := entered.1.trans live
  change Entered s (execute arguments framed)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi running]
  rw [move_effect _ .rdi .rsp (by exact running)]
  rw [step_mov_reg_mem .q .rsi (fromReg .rbx 104) (by exact running) rfl]
  constructor <;>
    simp (config := {decide := true}) [running, address, stack, argumentsBefore, memory,
      Ea.offset, Ea.addr, fromReg, Cpu.getReg, Value.writeView_q, Value.writeView, Value.trunc,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.RecordBuild.X86_64
