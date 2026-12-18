import Proofs.Discv5DeriveKeysRISCV64HashTrace
import Proofs.Discv5DeriveKeysRISCV64HashResume

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64 (extract extractCallee extractFrame ExtractCall extractStack)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.RISCV64
open Crypto.RISCV64 (Instruction Access reg_put Width)

private theorem entry_events (s : CPU) :
    runOpsEvents extractEntryCode s = extractEntryEvents s.pc (s.reg 2#5) := by
  simp (config := {decide := true}) [extractEntryCode, extractEntryEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses,
    Instruction.step, reg_put, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem return_events (s : CPU) :
    runOpsEvents extractReturnCode s = extractReturnEvents s.pc (s.reg 2#5) := by
  simp (config := {decide := true}) [extractReturnCode, extractReturnEvents, runOpsEvents,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses,
    Instruction.step, Width.load, BitVec.add_assoc]

def extractionLimit (c : ExtractInvocation base) :=
  entryStepBound c.salt.bytes.size c.ikm.bytes.size c.capacity + 6

structure Extraction (c : ExtractInvocation base) (v : CPU) (events : List (List Access)) : Prop where
  run : ProgramExecution base c.state events v
  result : ExtractResult base c.state v c.salt c.ikm c.capacity (fun _ => True)
  bound : events.length ≤ extractionLimit c
  trace : ∃ inner, events = c.events inner ∧
    EntryTrace base (extractCallee base c.state) c.salt c.ikm c.capacity inner

theorem extraction (c : ExtractInvocation base) : ∃ v events, Extraction c v events := by
  let s := c.state
  obtain ⟨serial, middle, inner, ran, result, trace, stack, link, bound⟩ := extract_serial c.caller
  change Crypto.HMACSHA256.RISCV64.ProgramExecution base s
    (runOpsEvents extractEntryCode s ++ inner ++ runOpsEvents extractReturnCode middle) serial at ran
  rw [entry_events, return_events, c.caller.pc, stack, link] at ran
  refine ⟨serial, c.events inner, ran, result, ?_, ⟨inner, rfl, trace⟩⟩
  simp only [ExtractInvocation.events, extractionLimit, extractEntryEvents, extractReturnEvents,
    List.length_append, List.length_cons, List.length_nil]
  omega

end Discv5.DeriveKeys.RISCV64
