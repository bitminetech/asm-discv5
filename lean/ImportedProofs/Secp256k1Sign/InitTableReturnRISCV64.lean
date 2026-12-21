import ImportedProofs.Secp256k1Sign.InitTableReadyRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {p : Placement} {layout : TranslatedMemory} {m n : RegisterMachine} {base : Address}

theorem IdentitySite.returned {tr} (h : IdentitySite f s c d)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .identity s))
    (after : VirtualState layout n t)
    (off : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p m (p.physical (f.stage + BitVec.ofNat 64 i)))
    (call : EntryCall p base m s.mem ⟨c.seq,[]⟩ [idEntry] c.key)
    (run : EntrySet.RISCV64.Completed base m n tr) :
    n.regs.get? .x10 = some 0 ∧ PublicSite f (evalArgs publicArgs t) c d := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have pos := entry_after h.sitePC v after call.entry run
  have change := entry_applied (m := s.mem) (n := t.mem) (c := c) (d := d) (xs := [])
    call.entry run (by rw [root];exact off)
    (by rw [root];exact h.blank.table)
    (List.cons.inj call.writes).1 call.incoming.stable
    (by rw [root];exact map.agrees after)
  rw [root] at change
  exact h.advance pos change

theorem PublicSite.returned {tr} (h : PublicSite f s c d) (ok : c.scalar = some d)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .publicEntry s))
    (after : VirtualState layout n t)
    (off : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬OwnsWrite p m (p.physical (f.stage + BitVec.ofNat 64 i)))
    (call : EntryCall p base m s.mem ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key)
    (run : EntrySet.RISCV64.Completed base m n tr) :
    n.regs.get? .x10 = some 0 ∧ EndpointSite f (evalArgs endpointArgs t) c d := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have pos := entry_after h.sitePC v after call.entry run
  have change := entry_applied (m := s.mem) (n := t.mem) (c := c) (d := d) (xs := [idEntry])
    call.entry run (by rw [root];exact off)
    (by rw [root];exact h.table)
    (List.cons.inj call.writes).1 call.incoming.stable
    (by rw [root];exact map.agrees after)
  rw [root] at change
  exact h.advance pos ok change

theorem EndpointSite.returned {tr} (h : EndpointSite f s c d) (ok : c.scalar = some d)
    (map : TableMap layout p f) (v : VirtualState layout m (invoke l f .endpoint s))
    (after : VirtualState layout n t)
    (off : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      ¬SetEndpoint.RISCV64.OwnsPhysical p m (p.physical (f.stage + BitVec.ofNat 64 i)))
    (call : EndpointCall p base m s.mem ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key)
    (run : SetEndpoint.RISCV64.Completed p base m n tr) :
    n.regs.get? .x10 = some 0 ∧ BuildSite f (evalArgs buildArgs t) c d := by
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have pos := endpoint_after h.sitePC v after call.entry run
  have change := endpoint_applied (m := s.mem) (n := t.mem) (c := c) (d := d) (xs := [idEntry,publicEntry d])
    call.entry run (by rw [root];exact off)
    (by rw [root];exact h.table)
    call.writes call.incoming.stable
    (by rw [root];exact map.agrees after)
  rw [root] at change
  exact h.advance pos ok change

end Discv5.Init.RISCV64
