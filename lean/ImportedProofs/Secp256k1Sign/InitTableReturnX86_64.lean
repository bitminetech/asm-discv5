import ImportedProofs.Secp256k1Sign.InitTableReadyX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.X86_64

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {g : Grants}

theorem IdentitySite.returned {tr} (h : IdentitySite f s c d)
    (space : Space f)
    (call : EntryCall g (invoke l f .identity s) (byteView s.mem) ⟨c.seq,[]⟩ [idEntry] c.key)
    (run : EntrySet.X86_64.Completed (invoke l f .identity s) t tr) :
    some (t.regs.rax) = some 0 ∧ PublicSite f (execute publicArgs t) c d := by
  have root : stateAddress (invoke l f .identity s) = f.stage := h.root
  have pos := entry_after h.sitePC call.entry run
  have change := entry_applied (m := (byteView s.mem)) (n := (byteView t.mem)) (c := c) (d := d) (xs := [])
    call.entry run (by rw [root];exact space.fits)
    (by rw [root];exact h.sitePC.entry_apart space)
    (by rw [root];exact h.blank.table)
    (List.cons.inj call.writes).1 call.incoming.stable
    (fun _ _ => rfl)
  rw [root] at change
  exact h.advance pos change

theorem PublicSite.returned {tr} (h : PublicSite f s c d) (ok : c.scalar = some d)
    (space : Space f)
    (call : EntryCall g (invoke l f .publicEntry s) (byteView s.mem) ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key)
    (run : EntrySet.X86_64.Completed (invoke l f .publicEntry s) t tr) :
    some (t.regs.rax) = some 0 ∧ EndpointSite f (execute endpointArgs t) c d := by
  have root : stateAddress (invoke l f .publicEntry s) = f.stage := h.root
  have pos := entry_after h.sitePC call.entry run
  have change := entry_applied (m := (byteView s.mem)) (n := (byteView t.mem)) (c := c) (d := d) (xs := [idEntry])
    call.entry run (by rw [root];exact space.fits)
    (by rw [root];exact h.sitePC.entry_apart space)
    (by rw [root];exact h.table)
    (List.cons.inj call.writes).1 call.incoming.stable
    (fun _ _ => rfl)
  rw [root] at change
  exact h.advance pos ok change

theorem EndpointSite.returned {tr} (h : EndpointSite f s c d) (ok : c.scalar = some d)
    (space : Space f)
    (call : EndpointCall g (invoke l f .endpoint s) (byteView s.mem) ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key)
    (run : SetEndpoint.X86_64.Completed g (invoke l f .endpoint s) t tr) :
    some (t.regs.rax) = some 0 ∧ BuildSite f (execute buildArgs t) c d := by
  have root : stateAddress (invoke l f .endpoint s) = f.stage := h.root
  have pos := endpoint_after h.sitePC call.entry run
  have change := endpoint_applied (m := (byteView s.mem)) (n := (byteView t.mem)) (c := c) (d := d) (xs := [idEntry,publicEntry d])
    call.entry run (by rw [root];exact space.fits)
    (by rw [root];exact h.sitePC.endpoint_apart space)
    (by rw [root];exact h.table)
    call.writes call.incoming.stable
    (fun _ _ => rfl)
  rw [root] at change
  exact h.advance pos ok change

end Discv5.Init.X86_64
