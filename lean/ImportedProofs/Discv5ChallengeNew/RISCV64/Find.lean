import ImportedProofs.Discv5ChallengeNew.RISCV64.Random
import Equal.Discv5NodeFindRISCV64

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.NodeFind.RISCV64 (Entry Completed Replay OwnedPhysical ABI resultAddress Granted)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedMemory projected_read)

structure FindGrant (layout : TranslatedMemory) (p : Placement) (base : Addr) (m : RegisterMachine) : Prop where
  entry : Entry p m base
  mapped : ∀ a, p.physical a = layout.backing a
  owned : ∀ a, OwnedPhysical p m a → layout.owned a

theorem find_serial {layout : TranslatedMemory} {p : Placement} {base : Addr} {m : RegisterMachine}
    {s : CPU} (grant : FindGrant layout p base m) (view : VirtualState layout m s) :
    ∃ final trace, Completed base m final trace ∧
      final.regs.get? .x10 = some (resultAddress p m) ∧
      ABI m final ∧ (∀ e ∈ trace, Granted p m base e) ∧
      Discv5.RISCV64.LinuxRAM.RAMFrame layout.owned m final ∧
      (∀ a, ¬OwnedPhysical p m (layout.backing a) →
        (projectedMemory layout final s.mem).read8 a = s.mem.read8 a) ∧
      (∀ u events, Replay base (link m) m events u → events.length ≤ trace.length) := by
  obtain ⟨final, trace, completed, _, _, bounded⟩ :=
    _root_.RISCV64.discv5_node_find.equal.termination p m base grant.entry
  obtain ⟨allowed, outside⟩ :=
    _root_.RISCV64.discv5_node_find.equal.memorySafety p m final base trace grant.entry completed
  refine ⟨final, trace, completed,
    _root_.RISCV64.discv5_node_find.equal.reference p m final base trace grant.entry completed,
    _root_.RISCV64.discv5_node_find.equal.abi p m final base trace grant.entry completed, allowed,
    ⟨fun a exterior => outside a (fun inside => exterior (grant.owned a inside)),
      (Discv5.NodeFind.RISCV64.verified_completed _root_.RISCV64.discv5_equal.equal grant.entry completed).1.frame.stable.2.present⟩,
    ?_, bounded⟩
  intro a retained
  classical
  by_cases seen : layout.observed a
  · rw [projected_read seen, outside _ retained]
    exact view.ram a seen
  · simp [projectedMemory, Arm64.Memory.read8, seen]

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.NodeFind.RISCV64 (Protected)

theorem find_peer_avoids {layout ordinary p base m final trace}
    (grant : FindGrant layout p base m) (path : Completed base m final trace)
    (seen : ∀ a, Protected p m base a → layout.observed a)
    (ordinaryMap : ∀ a, ordinary a → p.ordinary a)
    (peer : PeerWrite layout ordinary) :
    ∀ e ∈ trace,
      (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ peer.physical) ∧
      (∀ a w, e.read = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ peer.physical) ∧
      (∀ a w, e.write = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ peer.physical) := by
  apply _root_.RISCV64.discv5_node_find.equal.concurrency.1 p m final base trace peer.physical
    grant.entry path (ordinaryMap _ peer.writable)
  rintro ⟨a, loan, backing⟩
  exact peer.apart a (seen a loan) ((grant.mapped a).symm.trans backing)

end Discv5.ChallengeNew.RISCV64
