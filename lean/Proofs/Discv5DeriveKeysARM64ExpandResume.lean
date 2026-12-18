import Proofs.Discv5DeriveKeysARM64ExpandReturn

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.ARM64 (expandBuffers expand ExpandCall ExpandInvocation expandProgram)
open Crypto.HKDFSHA256.ARM64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.ARM64 (ExpandResult expandStepBound)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)

structure Expansion (c : ExpandInvocation base) (v : State)
    (events : List InstructionObservation) : Prop where
  run : NativeExecution base c.state events v
  bound : events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size
  result : ExpandResult c.buffers c.state v c.prk c.info c.length (fun _ => True)

theorem expand_execution (c : ExpandInvocation base) : ∃ v events, Expansion c v events := by
  obtain ⟨out, events, run, count, result⟩ := c.caller.execution
  exact ⟨out, events, run.native_execution result.live, count, result⟩

theorem ExpandSite.resume (site : ExpandSite layout s u secret)
    (h : Layout s) (result : ExpandResult (expansion u) u v (keyList (inputs s) secret) (context (inputs s)) 32
      (fun _ => True))
    {events} (run : NativeExecution base u events v)
    : Active s v ∧ v.pc = s.pc + 312#64 := by
  obtain ⟨saved, outside⟩ := site.kept h result
  refine ⟨⟨?_, ?_, ?_, ?_, saved, outside, result.live, site.progress.trans (hash_forward run)⟩,
    result.pc.trans site.link⟩
  · exact result.sp.trans site.stack
  · exact Eq.trans (show v.readReg64 .x21 = u.readReg64 .x21 from result.saved ⟨4, by decide⟩) site.challenge
  · exact Eq.trans (show v.readReg64 .x22 = u.readReg64 .x22 from result.saved ⟨5, by decide⟩) site.ids
  · exact Eq.trans (show v.readReg64 .x23 = u.readReg64 .x23 from result.saved ⟨6, by decide⟩) site.destination

theorem ExpandSite.complete (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : ExpandImage (hmacBase layout s) s)
    (initial : Admitted layout s)
    (answer : Answer s secret) {events}
    (ex : Expansion (site.invocation h g i) v events) :
    events.length ≤ expandStepBound 32 90 ∧
    Active s v ∧ Published v (written v) ∧ ReadyToLeave s (successTail v) ∧
      Completed s (runDecoded leave (successTail v)) := by
  have count := ex.bound
  change events.length ≤ expandStepBound (prk (inputs s) secret).size
    (info (inputs s).initiator (inputs s).recipient).size at count
  rw [prk_size, info_size] at count
  obtain ⟨active, pc⟩ := site.resume h ex.result ex.run
  exact ⟨count, active, active.complete initial pc answer (site.derived ex.result).2⟩

end Discv5.DeriveKeys.ARM64
