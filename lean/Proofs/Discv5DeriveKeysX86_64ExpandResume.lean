import Proofs.Discv5DeriveKeysX86_64ExpandReturn

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.X86_64 (expandBuffers expand ExpandCall ExpandInvocation returnSlot expandImage)
open Crypto.HKDFSHA256.X86_64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HKDFSHA256.X86_64 (ExpandResult expandStepBound)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

structure Expansion (c : ExpandInvocation base) (v : Cpu)
    (events : List Event) : Prop where
  run : LinkedExecution base c.authority c.state events v
  bound : events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size
  result : ExpandResult c.buffers c.state v c.prk c.info c.length (fun _ => True)

theorem expand_execution (c : ExpandInvocation base) : ∃ v events, Expansion c v events := by
  obtain ⟨out, events, run, count, result⟩ := c.caller.execution
  exact ⟨out, events, run, count, result⟩

theorem ExpandSite.resume (site : ExpandSite layout s u secret)
    (h : Layout s) (result : ExpandResult (expansion u) u v (keyList (inputs s) secret) (context (inputs s)) 32
      (fun _ => True))
    : Active s v ∧ v.rip = s.rip + 383#64 := by
  obtain ⟨saved, outside⟩ := site.kept h result
  refine ⟨⟨?_, ?_, ?_, ?_, saved, outside, result.live, result.direction⟩,
    result.pc.trans site.link⟩
  · rw [result.sp, site.stack]; bv_omega
  · exact Eq.trans (show v.regs.get .r12 = u.regs.get .r12 from result.saved ⟨2, by decide⟩) site.challenge
  · exact Eq.trans (show v.regs.get .r13 = u.regs.get .r13 from result.saved ⟨3, by decide⟩) site.ids
  · exact Eq.trans (show v.regs.get .r14 = u.regs.get .r14 from result.saved ⟨4, by decide⟩) site.destination

theorem ExpandSite.complete (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : ExpandImage (hmacBase layout s) s a)
    (target : canonical (Setup.expand.link s) = true)
    (initial : Admitted layout s a) (skip : canonical (s.rip + 439#64) = true)
    (answer : Answer s secret) {events}
    (ex : Expansion (site.invocation h g i target) v events) :
    events.length ≤ expandStepBound 32 90 ∧
    Active s v ∧ Published v (written v) ∧ ReadyToLeave s (successTail v) ∧
      Completed s (execute leave (successTail v)) := by
  have count := ex.bound
  change events.length ≤ expandStepBound (prk (inputs s) secret).size
    (info (inputs s).initiator (inputs s).recipient).size at count
  rw [prk_size, info_size] at count
  obtain ⟨active, pc⟩ := site.resume h ex.result
  exact ⟨count, active, active.complete initial pc skip answer (site.derived ex.result).2⟩

end Discv5.DeriveKeys.X86_64
