import Proofs.Discv5SessionPutRISCV64PatchEntry
import Proofs.Discv5SessionPutRISCV64Public

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (slotData request endpointBytes mappedBytes_equal)
open Discv5.SessionFind (slotCount)

theorem peer_avoids {p : Placement} {s : Machine} {base phys : Address} {e : Access}
    (peer : Peer p s base phys) (granted : Granted p s base e) :
    (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ phys) ∧
    (∀ a w, e.read = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys) ∧
    (∀ a w, e.write = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys) :=
  ⟨fun f hit i hi => peer.code _ ((granted.1 f hit).2 i hi).1,
    fun a w signature i hi => peer.read _ (granted.2.1 a w signature i hi).1,
    fun a w signature i hi => peer.write _ (granted.2.2 a w signature i hi).1⟩

theorem peer_unchanged {p : Placement} {s t : Machine} {base phys : Address} {trace : List Access}
    (entry : Entry p s base) (run : Completed base s t trace) (peer : Peer p s base phys) :
    t.mem[phys.toNat]? = s.mem[phys.toNat]? :=
  (functional entry run.1 run.2).frame.2 _ (fun ⟨addr, loan, eq⟩ => peer.write addr loan eq)

theorem peer_initial_replay {p : Placement} {s t : Machine} {base phys : Address} {trace : List Access}
    (entry : Entry p s base) (completed : Completed base s t trace)
    (peer : Peer p s base phys) (b : BitVec 8) :
    ∃ u, Completed base (patchRAM s phys b) u trace ∧
      u.regs.get? .x10 = t.regs.get? .x10 ∧ u.mem[phys.toNat]? = some b := by
  let start := patchRAM s phys b
  have patchEntry := patch_entry entry peer b
  have same := patch_public entry peer b
  have outside : Peer p start base phys := by
    have tableRegion : tableLoan p start = tableLoan p s := congrArg
      (fun a => (⟨a, Discv5.SessionFind.slotCount * Discv5.SessionFind.slotSize⟩ : Region)) same.table.symm
    have output : outputSlot p start = outputSlot p s :=
      congrArg (fun a => (⟨a, Discv5.SessionFind.slotSize⟩ : Region)) (public_selection same).symm
    refine ⟨peer.ordinary, peer.code, ?_, ?_⟩
    · intro a loan
      apply peer.read
      unfold Readable ImmutableData at *
      rw [tableRegion, output] at loan
      exact loan
    · intro a loan
      apply peer.write
      unfold Writable at *
      rw [output] at loan
      exact loan
  obtain ⟨u, events, more, _, _, _, result⟩ := execution patchEntry
  have moreDone : Completed base start u events := ⟨more, result.pc⟩
  obtain ⟨sameEvents, _, out⟩ := public_completion entry patchEntry same completed moreDone
  exact ⟨u, sameEvents.symm ▸ moreDone, out.symm,
    (peer_unchanged patchEntry moreDone outside).trans (Discv5.Copy.RISCV64.patchRAM_at s phys b)⟩

end Discv5.SessionPut.RISCV64
