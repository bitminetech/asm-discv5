import ImportedProofs.Discv5RandomRISCV64.Resume

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyPeer applyHistory)

def allowsPeer {layout : TranslatedMemory} {ordinary : Addr → Prop} (permitted : Addr → Prop)
    (schedule : List (Option (PeerWrite layout ordinary))) : Prop :=
  ∀ peer, some peer ∈ schedule → permitted peer.physical

theorem peer_frame {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {permitted : Addr → Prop} (m : RegisterMachine) (peer : Option (PeerWrite layout ordinary))
    (grant : allowsPeer permitted [peer]) : RAMFrame permitted m (applyPeer m peer) := by
  cases peer with
  | none => exact RAMFrame.refl _ _
  | some p => exact RAMFrame.insert (grant p List.mem_cons_self) p.byte

theorem history_frame {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {permitted : Addr → Prop} (m : RegisterMachine) (history : List (Option (PeerWrite layout ordinary)))
    (grant : allowsPeer permitted history) : RAMFrame permitted m (applyHistory history m) := by
  induction history with
  | nil => exact RAMFrame.refl _ _
  | cons peer tail ih =>
    exact (ih (fun p h => grant p (List.mem_cons_of_mem _ h))).trans
      (peer_frame _ peer (fun p h => grant p (by rw [List.mem_singleton] at h; exact h.symm ▸ List.mem_cons_self)))

end Discv5.Random.RISCV64
