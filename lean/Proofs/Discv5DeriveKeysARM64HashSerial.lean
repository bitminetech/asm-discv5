import Proofs.Discv5DeriveKeysARM64HashResume

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64 (extract extractCallee extractFrame ExtractCall extractProgram extractStack)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.ARM64
open Crypto.ARM64.Imported (InstructionObservation)

def extractionLimit (c : ExtractInvocation base) :=
  entryStepBound c.salt.bytes.size c.ikm.bytes.size + 5

structure Extraction (c : ExtractInvocation base) (v : State) (events : List InstructionObservation) : Prop where
  run : NativeExecution base c.state events v
  result : ExtractResult base c.state v c.salt c.ikm c.capacity (fun _ => True)
  bound : events.length ≤ extractionLimit c
  trace : ∃ inner, events = c.events inner ∧
    EntryTrace base (extractCallee base c.state) c.salt c.ikm c.capacity inner

theorem extraction (c : ExtractInvocation base) : ∃ v events, Extraction c v events := by
  let s := c.state
  obtain ⟨serial, middle, inner, ran, value, trace, stack, link, returnWord, _, aligned, rd0, rd8⟩ :=
    extract_serial c.caller
  have alignment : (extractStack s).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned s.sp 16 c.caller.stackAligned (by decide)
      (Nat.le_trans (by decide : 16 ≤ 816) c.caller.stackAvailable)
  have first := extract_entry_events base s c.caller.pc
    (by
      change ((c.state.sp &&& 15#64) == 0#64) = true
      rw [Crypto.HMACSHA256.ARM64.stack_mask _ c.caller.stackAligned]
      rfl)
    (Crypto.HMACSHA256.ARM64.stack_mask _ alignment) c.caller.writeFirst c.caller.writeSecond
  have last := extract_return_events middle aligned rd0 rd8
  change Crypto.HMACSHA256.ARM64.NativeExecution base s
    (Crypto.HMACSHA256.ARM64.decodedEvents extractEntryCode s ++
      (inner ++ Crypto.HMACSHA256.ARM64.decodedEvents extractReturnCode middle)) serial at ran
  rw [first, last, returnWord, stack, link] at ran
  refine ⟨serial, c.events inner, ran, value, ?_, ⟨inner, rfl, trace⟩⟩
  have bound := entry_trace_step_bound trace
  simp only [ExtractInvocation.events, extractionLimit, extractEntryEvents, extractReturnEvents,
    List.length_append, List.length_cons, List.length_nil]
  omega

end Discv5.DeriveKeys.ARM64
