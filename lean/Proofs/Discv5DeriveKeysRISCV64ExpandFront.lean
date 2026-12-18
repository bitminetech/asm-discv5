import Proofs.Discv5DeriveKeysRISCV64ExpandResume

namespace Discv5.DeriveKeys.RISCV64.HashTrace

open Crypto.RISCV64 Crypto.Reference Crypto.HKDFSHA256
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

attribute [local simp] good_nil good_cons good_append fetch_only read_only write_only event_nil delta

@[local simp] theorem expand_addr (b : Addr) : routineAddress b expand = b + 320#64 := rfl

variable {s t : CPU} {b : ExpandBuffers} {base : Addr} {input : ByteList} {events : List (List Access)}

theorem initial (base : Addr) (s : CPU) (input : ByteList) :
    Good base (preflightEvents base (expansion s) s input 32) := by
  have scratch : (expansion s).scratch.bytes = 224 := rfl
  have output : (expansion s).output.bytes = 56 := rfl
  simp only [preflightEvents, scratch, output, if_neg (show ¬ hkdfMaxLength < 32 by decide),
    if_neg (show ¬ 224 < 129 by decide), if_neg (show ¬ 56 < 24 by decide)]
  split <;>
    simp [prologueEvents, spillEvents, frameSlots, lengthEvents, scratchEvents,
      outputEvents, fetchEvents, BitVec.add_assoc] <;> decide +kernel

theorem key_setup (pc : s.pc = routineAddress base expand + 94#64) :
    Good base (runOpsEvents expandKeyCode s) := by
  simp (config := {decide := true}) [expandKeyCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

theorem context_setup (pc : s.pc = routineAddress base expand + 102#64) :
    Good base (runOpsEvents infoCode s) := by
  simp (config := {decide := true}) [infoCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

theorem seed_setup (pc : s.pc = routineAddress base expand + 156#64) :
    Good base (runOpsEvents seedHeaderCode s ++ runOpsEvents seedRegisterCode (seedHeaderState s)) := by
  have next : (seedHeaderState s).pc = s.pc + 20#64 := rfl
  simp (config := {decide := true}) [seedHeaderCode, seedRegisterCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, next, pc, BitVec.add_assoc]

theorem finish_setup (pc : s.pc = routineAddress base expand + 374#64) :
    Good base (runOpsEvents finishCallCode s) := by
  simp (config := {decide := true}) [finishCallCode, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Instruction.step, pc, BitVec.add_assoc]

end Discv5.DeriveKeys.RISCV64.HashTrace
