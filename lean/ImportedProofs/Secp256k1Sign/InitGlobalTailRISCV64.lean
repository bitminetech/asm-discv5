import ImportedProofs.Secp256k1Sign.InitGlobalFrontRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 45000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {a : Config} {d : Fn}
    {s t v : CPU} {e : Edge}

theorem EntryRun.globals {r : EntryLoan g e s} {tr} (h : EntryRun r t tr) : Globals s t := by
  obtain ⟨_,_,proj,rfl⟩ := h.run
  exact projected_globals proj

theorem EndpointRun.globals {r : EndpointLoan g e s} {tr} (h : EndpointRun r t tr) : Globals s t := by
  obtain ⟨_,_,proj,rfl⟩ := h.run
  exact projected_globals proj

theorem Setters.globals {z tr} (h : Setters g s a d z tr) : Globals s (toBuild z.network) := by
  obtain ⟨_,entry⟩ := h.identity
  obtain ⟨_,key⟩ := h.key
  obtain ⟨_,net⟩ := h.endpoint
  have first := entry.globals.trans (Globals.localOps _ publicArgs (by decide) (by decide))
  have next := (first.trans key.globals).trans (Globals.localOps _ endpointArgs (by decide) (by decide))
  exact (next.trans net.globals).trans (Globals.localOps _ buildArgs (by decide) (by decide))

theorem SignRun.globals {tr} (h : SignRun p s t a d tr) : Globals s (afterBuild t) := by
  obtain ⟨_,r,_,done,_⟩ := h.ran
  obtain ⟨_,_,_,_,seen,_⟩ := done.1
  let call := h.site.mount r.grant r.cpu r.input
  have abi := (seen.guarantees (call.entry r.env)).2.1.2.1
  have back : Globals r.grant.cpu (afterBuild t) := by
    intro j r
    rcases r with rfl | rfl
    · exact abi.gp
    · exact abi.tp
  rw [r.cpu] at back
  exact (invoke_globals s f p.link .build).trans back

theorem Tail.globals {tr} (h : Tail p s a t tr) : Globals s t := by
  have test : Globals s (status.step s) := Globals.localOps s [status] (by decide) (by decide)
  cases h with
  | rollback => exact test
  | published good start copy move next zero fill =>
    have first := test.trans (Globals.localOps _ publishArgs (by decide) (by decide))
    have middle := (first.trans move.globals).trans (Globals.localOps _ clearArgs (by decide) (by decide))
    exact (middle.trans fill.globals).trans (Globals.localOps _ [ok] (by decide) (by decide))

theorem Transaction.globals {z tr} (h : Transaction g label s a d z v tr)
    (access : FrontAccess p label s a) : Globals s v :=
  (((h.run.front.globals access).trans h.run.table.globals).trans h.run.sign.globals).trans
    h.tail.globals

end Discv5.Init.RISCV64
