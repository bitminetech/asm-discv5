import Proofs.Discv5DeriveKeysRISCV64ExpandReturn

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.RISCV64 (expandBuffers expand ExpandCall ExpandInvocation)
open Crypto.HKDFSHA256.RISCV64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.RISCV64 (ExpandResult expandStepBound)
open Crypto.RISCV64 (Access)

structure Expansion (c : ExpandInvocation base) (v : CPU)
    (events : List (List Access)) : Prop where
  run : ProgramExecution base c.state events v
  bound : events.length ≤ expandStepBound c.prk.bytes.size c.info.bytes.size
  result : ExpandResult c.buffers c.state v c.prk c.info c.length (fun _ => True)
  safe : ∀ e ∈ events, SafeEvent base e

theorem ExpandSite.resume (site : ExpandSite layout s u secret)
    (h : Layout s) (result : ExpandResult (expansion u) u v (keyList (inputs s) secret) (context (inputs s)) 32
      (fun _ => True))
    {events} (run : ProgramExecution base u events v)
    (code : ShaCode (shaAddress base) u.mem) (safe : ∀ e ∈ events, SafeEvent base e)
    : Active s v ∧ v.pc = s.pc + 264#64 := by
  obtain ⟨saved, outside⟩ := site.kept h result
  refine ⟨⟨?_, ?_, ?_, ?_, saved, outside, (run_reg run code safe (r := 3#5) (.inl rfl)).trans site.gp,
    (run_reg run code safe (r := 4#5) (.inr rfl)).trans site.tp,
    site.progress.trans ⟨run.perm, fun p => (run.permissions p 1).2⟩⟩,
    result.pc.trans site.link⟩
  · exact result.sp.trans site.stack
  · exact Eq.trans (show v.reg 19 = u.reg 19 from result.saved ⟨4, by decide⟩) site.challenge
  · exact Eq.trans (show v.reg 20 = u.reg 20 from result.saved ⟨5, by decide⟩) site.ids
  · exact Eq.trans (show v.reg 21 = u.reg 21 from result.saved ⟨6, by decide⟩) site.destination

theorem ExpandSite.complete (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : ExpandImage (hmacBase layout s) s)
    (target : (Setup.expand.link s).toNat % 2 = 0)
    (initial : Admitted layout s)
    (answer : Answer s secret) {events}
    (ex : Expansion (site.invocation h g i target) v events) :
    events.length ≤ expandStepBound 32 90 ∧
    Active s v ∧ Published v (written v) ∧ ReadyToLeave s (successTail v) ∧
      Completed s (exitState (successTail v)) := by
  have count := ex.bound
  change events.length ≤ expandStepBound (prk (inputs s) secret).size
    (info (inputs s).initiator (inputs s).recipient).size at count
  rw [prk_size, info_size] at count
  obtain ⟨active, pc⟩ := site.resume h ex.result ex.run
    (i.shaAt site.outside site.progress) ex.safe
  exact ⟨count, active, active.complete initial pc answer (site.derived ex.result).2⟩

end Discv5.DeriveKeys.RISCV64
