import ImportedProofs.Secp256k1Sign.InitTableReadyARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.ARM64

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}


theorem IdentitySite.returned {tr} (h : IdentitySite f s c d)
    (space : Space f)
    (call : EntryCall (invoke l f .identity s) s.mem ⟨c.seq,[]⟩ [idEntry] c.key)
    (run : EntrySet.ARM64.Completed (invoke l f .identity s) t tr) :
    some (t.readReg64 .x0) = some 0 ∧ PublicSite f (runDecoded publicArgs t) c d := by
  have root : stateAddress (invoke l f .identity s) = f.stage := h.root
  have pos := entry_after h.sitePC call.entry run
  have change := entry_applied (m := s.mem) (n := t.mem) (c := c) (d := d) (xs := [])
    call.entry run (by rw [root];exact space.fits)
    (by rw [root];exact h.sitePC.entry_apart space)
    (by rw [root];exact h.blank.table)
    (List.cons.inj call.writes).1 call.incoming.stable
    (fun _ _ => rfl)
  rw [root] at change
  exact h.advance pos change

theorem PublicSite.returned {tr} (h : PublicSite f s c d) (ok : c.scalar = some d)
    (space : Space f)
    (call : EntryCall (invoke l f .publicEntry s) s.mem ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key)
    (run : EntrySet.ARM64.Completed (invoke l f .publicEntry s) t tr) :
    some (t.readReg64 .x0) = some 0 ∧ EndpointSite f (runDecoded endpointArgs t) c d := by
  have root : stateAddress (invoke l f .publicEntry s) = f.stage := h.root
  have pos := entry_after h.sitePC call.entry run
  have change := entry_applied (m := s.mem) (n := t.mem) (c := c) (d := d) (xs := [idEntry])
    call.entry run (by rw [root];exact space.fits)
    (by rw [root];exact h.sitePC.entry_apart space)
    (by rw [root];exact h.table)
    (List.cons.inj call.writes).1 call.incoming.stable
    (fun _ _ => rfl)
  rw [root] at change
  exact h.advance pos ok change

theorem EndpointSite.returned {tr} (h : EndpointSite f s c d) (ok : c.scalar = some d)
    (space : Space f)
    (call : EndpointCall (invoke l f .endpoint s) s.mem ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key)
    (run : SetEndpoint.ARM64.Completed (invoke l f .endpoint s) t tr) :
    some (t.readReg64 .x0) = some 0 ∧ BuildSite f (runDecoded buildArgs t) c d := by
  have root : stateAddress (invoke l f .endpoint s) = f.stage := h.root
  have pos := endpoint_after h.sitePC call.entry run
  have change := endpoint_applied (m := s.mem) (n := t.mem) (c := c) (d := d) (xs := [idEntry,publicEntry d])
    call.entry run (by rw [root];exact space.fits)
    (by rw [root];exact h.sitePC.endpoint_apart space)
    (by rw [root];exact h.table)
    call.writes call.incoming.stable
    (fun _ _ => rfl)
  rw [root] at change
  exact h.advance pos ok change

end Discv5.Init.ARM64
