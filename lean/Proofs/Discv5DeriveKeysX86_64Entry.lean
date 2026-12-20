import Proofs.Discv5DeriveKeysX86_64Code
import Proofs.P256PointLoad.X86Native

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack entered_caller_state
  caller_enter_execution execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

open Crypto.X86_64 (savedReg)

def returnPC (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

structure Returned (s body out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = body.regs.get .rax
  memory : out.mem = body.mem
  live : out.ms = none

def storeImm (r : GPR) (off : Int) (v : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some r, disp := off}) (.imm v), len⟩

theorem store_effect (s : Cpu) (r : GPR) (off : Int) (v : Val) (n : Nat)
    (live : s.ms = none) :
    step (storeImm r off v n) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get r + (off : BitVec 64)) v
        rip := s.rip + BitVec.ofNat 64 n } := by
  simp [storeImm, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Size.mask, Ea.addr, Ea.offset]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

def arguments : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx, move .r14 .r8,
   storeImm .rsp 16 33 9, storeImm .rsp 0 64 8, storeImm .rsp 8 24 9,
   move .rdi .rbp, move .rsi .rbx, ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩]

def entry : List Instr := callerEnter 760 7 ++ arguments

theorem entry_decode (layout : LinkLayout) :
    ((offsets.take 18).map (decodeAt layout)) = entry.map some := by
  cases layout <;> decide +kernel

def frameSP (s : Cpu) := s.regs.get .rsp - 808#64

def preparedMemory (s : Cpu) :=
  (((pushedMemory s 6).writeSize .q (frameSP s + 16) 33).writeSize .q
    (frameSP s) 64).writeSize .q (frameSP s + 8) 24

structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x45#64
  stack : t.regs.get .rsp = frameSP s
  key : t.regs.get .rbx = s.regs.get .rdi
  peer : t.regs.get .rbp = s.regs.get .rsi
  challenge : t.regs.get .r12 = s.regs.get .rdx
  ids : t.regs.get .r13 = s.regs.get .rcx
  output : t.regs.get .r14 = s.regs.get .r8
  publicKey : t.regs.get .rdi = s.regs.get .rsi
  privateKey : t.regs.get .rsi = s.regs.get .rdi
  shared : t.regs.get .rdx = frameSP s + 24
  memory : t.mem = preparedMemory s
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : Cpu) (live : s.ms = none) : Entered s (execute entry s) := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 760 7
  have entered := entered_caller_state s 760 7
  have address : framed.rip = s.rip + 17#64 := entered.2.1
  have stack : framed.regs.get .rsp = s.regs.get .rsp - 808#64 := by
    change (enteredCaller s 760 7).regs.get .rsp = _
    rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have argumentsBefore (reg : GPR) (other : reg ≠ .rsp) :
      framed.regs.get reg = s.regs.get reg := by
    change (enteredCaller s 760 7).regs.get reg = _
    rw [entered.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have memory : framed.mem = pushedMemory s 6 := entered.2.2.2
  have running : framed.ms = none := entered.1.trans live
  change Entered s (execute arguments framed)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi running]
  rw [move_effect _ .rbp .rsi (by exact running)]
  rw [move_effect _ .r12 .rdx (by exact running)]
  rw [move_effect _ .r13 .rcx (by exact running)]
  rw [move_effect _ .r14 .r8 (by exact running)]
  rw [store_effect _ .rsp 16 33 9 (by exact running)]
  rw [store_effect _ .rsp 0 64 8 (by exact running)]
  rw [store_effect _ .rsp 8 24 9 (by exact running)]
  rw [move_effect _ .rdi .rbp (by exact running)]
  rw [move_effect _ .rsi .rbx (by exact running)]
  rw [step_lea .q .rdx _ (by exact running) rfl]
  constructor <;>
    simp (config := {decide := true}) [preparedMemory, frameSP, running, address, stack, argumentsBefore, memory, Ea.offset,
      Value.writeView_q, Value.writeView, Value.trunc, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Discv5.DeriveKeys.X86_64
