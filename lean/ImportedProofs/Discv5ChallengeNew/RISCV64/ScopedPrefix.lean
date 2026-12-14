import ImportedProofs.Discv5ChallengeNew.RISCV64.NativePrefix

import ImportedProofs.Discv5RandomRISCV64.Footprint

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}

open Discv5.Reseed.RISCV64 (applyHistory frame_widen applyPeer)
open Discv5.Random.RISCV64 (allowsPeer history_frame peer_frame)

def Footprint (m : RegisterMachine) (peers : List (Option (PeerWrite layout ordinary)))
    (out : RegisterMachine) :=
  ∀ permitted : Addr → Prop, (∀ a, layout.owned a → permitted a) →
    allowsPeer permitted peers → RAMFrame permitted m out

theorem history_footprint {out : RegisterMachine} (writes : RAMFrame layout.owned m out)
    (peers : List (Option (PeerWrite layout ordinary))) :
    Footprint m peers (applyHistory peers.reverse out) := by
  intro permitted lease grant
  exact (frame_widen writes lease).trans
    (history_frame _ _ (fun peer h => grant peer (List.mem_reverse.mp h)))

structure ScopedPrefix (layout : TranslatedMemory) (ordinary : Addr → Prop) (stop : Addr)
    (m : RegisterMachine) (peers : List (Option (PeerWrite layout ordinary))) (code : List instruction)
    (out : RegisterMachine) : Prop where
  native : NativePrefix layout ordinary stop m peers code out
  writes : Footprint m peers out

theorem ScopedPrefix.done {stop : Addr} (m : RegisterMachine) :
    ScopedPrefix layout ordinary stop m [] [] m :=
  ⟨.done _, fun permitted _ _ => RAMFrame.refl permitted _⟩

theorem ScopedPrefix.retire {stop : Addr} {n out : RegisterMachine} {peer peers op code}
    (live : m.regs.get? .PC ≠ some stop)
    (step : stepScalar.run (applyPeer m peer) = .ok (some op) n)
    (frame : RAMFrame layout.owned (applyPeer m peer) n)
    (tail : ScopedPrefix layout ordinary stop n peers code out) :
    ScopedPrefix layout ordinary stop m (peer :: peers) (op :: code) out := by
  refine ⟨.retire live step tail.native, ?_⟩
  intro permitted lease grant
  have first := peer_frame m peer (permitted := permitted) (by
    intro p h
    apply grant
    exact List.mem_append_left peers h)
  exact (first.trans (frame_widen frame lease)).trans (tail.writes _ lease
    (fun p h => grant p (List.mem_cons_of_mem _ h)))

theorem ScopedPrefix.append {stop : Addr} {n out : RegisterMachine} {xs ys code more}
    (first : ScopedPrefix layout ordinary stop m xs code n)
    (second : ScopedPrefix layout ordinary stop n ys more out) :
    ScopedPrefix layout ordinary stop m (xs ++ ys) (code ++ more) out :=
  ⟨first.native.append second.native, fun _ lease grant =>
    (first.writes _ lease (allowsPeer.append_left grant)).trans
      (second.writes _ lease (allowsPeer.append_right grant))⟩

end Discv5.ChallengeNew.RISCV64
