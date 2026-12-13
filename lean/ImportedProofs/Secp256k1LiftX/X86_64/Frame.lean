import ImportedProofs.Secp256k1LiftX.X86_64.Tag
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state
  execute_append immediate immediate_effect move move_effect)

def pool : Instr :=
  ⟨.lea .q .r15 { ripRel := true, disp := 0x133a#64 }, 7⟩

def arguments : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, pool, immediate .rax 5#64]

def enterCode : List Instr := callerEnter 200#64 7 ++ arguments
def leaveCode : List Instr := returnCode 200#64 7

theorem frame_code_matches :
    (instructions.take 11).mapM decodeChunk = some enterCode ∧
      (instructions.drop (instructions.length - 8)).mapM decodeChunk = some leaveCode ∧
      byteLength (instructions.take 11) = 0x23 ∧
      byteLength (instructions.take (instructions.length - 8)) = 0x234 := by decide +kernel

structure Captured (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 18#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rdi
  input : t.regs.get .rbp = s.regs.get .rsi
  pool : t.regs.get .r15 = s.rip + 0x1347#64
  status : t.regs.get .rax = 5#64
  memory : t.mem = s.mem
  live : t.ms = none

set_option linter.unusedSimpArgs false in
private theorem capture (s : Cpu) (live : s.ms = none) : Captured s (execute arguments s) := by
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [pool, step_lea .q .r15 _ (by rfl) rfl, immediate_effect _ _ _ (by decide) (by rfl)]
  constructor <;> simp (config := {decide := true}) [live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

structure Entered (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 35#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 248#64
  output : t.regs.get .rbx = s.regs.get .rdi
  input : t.regs.get .rbp = s.regs.get .rsi
  modulus : t.regs.get .r15 = s.rip + 0x1358#64
  status : t.regs.get .rax = 5#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

theorem enter_effect (s : Cpu) (live : s.ms = none) : Entered s (execute enterCode s) := by
  rw [enterCode, execute_append, caller_enter_execution _ _ _ live]
  let frame := enteredCaller s 200#64 7
  obtain ⟨alive, pc, regs, mem⟩ := entered_caller_state s 200#64 7
  have body := capture frame (alive.trans live)
  refine ⟨?_, ?_, ?_, ?_, ?_, body.status, body.memory.trans mem, body.live⟩
  · rw [body.pc, show frame.rip = s.rip + 17#64 from pc, BitVec.add_assoc]
    rfl
  · rw [body.stack, show frame.regs = _ from regs, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  · rw [body.output, show frame.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [body.input, show frame.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [body.pool, show frame.rip = s.rip + 17#64 from pc, BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1LiftX.X86_64
