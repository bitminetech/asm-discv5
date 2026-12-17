import ImportedProofs.Discv5Timers.Stride
import ImportedProofs.Discv5Timers.RISCV64Decisions
import Proofs.Discv5TimersRISCV64Segments
import Proofs.Discv5TimersRISCV64Calls

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem request_iteration {p : Placement} {base stop table : Word} {s : Machine} {j : Nat}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 30))
    (lt : j < 32) (ptr : s.regs.get? .x18 = some (entryAt table 152 j))
    (count : s.regs.get? .x19 = some (remaining 32 j)) :
    let u := nextRequestState base (entryAt table 152 j) (remaining 32 j) s
    let t := moreRequestsState base (remaining 32 (j+1)) u
    BodyReplay base stop s (nextRequestTrace base ++ moreRequestsTrace base) t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base (position (requestPoint (j+1)))) ∧
      t.regs.get? .x18 = some (entryAt table 152 (j+1)) ∧
      t.regs.get? .x19 = some (remaining 32 (j+1)) ∧ t.mem = s.mem := by
  let u := nextRequestState base (entryAt table 152 j) (remaining 32 j) s
  obtain ⟨r,k⟩ := nextRequest_run region pc ptr count
  have dec : u.regs.get? .x19 = some (remaining 32 (j+1)) := by
    rw [← remaining_step lt, BitVec.sub_eq_add_neg]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨b,h⟩ := moreRequests_run (s := u) (fun t a e => region t (k.trans a) e) (read_put _ _ _) dec
  refine ⟨r.append b,k.trans h,?_,?_,?_,rfl⟩
  · have point : moreRequestsTarget (remaining 32 (j+1)) = position (requestPoint (j+1)) := by
      unfold remaining
      rw [show 32 - (j+1) = 32 - j - 1 by omega]
      exact request_next lt
    rw [← point]
    exact read_put _ _ _
  · dsimp only [moreRequestsState,branchState,nextRequestState]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),← entry_step]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · dsimp only [moreRequestsState,branchState]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact dec

theorem peer_iteration {p : Placement} {base stop table : Word} {s : Machine} {j : Nat}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (lt : j < NodeFind.slotCount) (ptr : s.regs.get? .x18 = some (entryAt table 448 j))
    (count : s.regs.get? .x19 = some (remaining NodeFind.slotCount j)) :
    let u := nextPeerState base (entryAt table 448 j) (remaining NodeFind.slotCount j) s
    let t := morePeersState base (remaining NodeFind.slotCount (j+1)) u
    BodyReplay base stop s (nextPeerTrace base ++ morePeersTrace base) t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base (position (peerPoint (j+1)))) ∧
      t.regs.get? .x18 = some (entryAt table 448 (j+1)) ∧
      t.regs.get? .x19 = some (remaining NodeFind.slotCount (j+1)) ∧ t.mem = s.mem := by
  let u := nextPeerState base (entryAt table 448 j) (remaining NodeFind.slotCount j) s
  obtain ⟨r,k⟩ := nextPeer_run region pc ptr count
  have dec : u.regs.get? .x19 = some (remaining NodeFind.slotCount (j+1)) := by
    rw [← remaining_step lt, BitVec.sub_eq_add_neg]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨b,h⟩ := morePeers_run (s := u) (fun t a e => region t (k.trans a) e) (read_put _ _ _) dec
  refine ⟨r.append b,k.trans h,?_,?_,?_,rfl⟩
  · have point : morePeersTarget (remaining NodeFind.slotCount (j+1)) = position (peerPoint (j+1)) := by
      unfold remaining
      rw [show NodeFind.slotCount - (j+1) = NodeFind.slotCount - j - 1 by omega]
      exact peer_next lt
    rw [← point]
    exact read_put _ _ _
  · dsimp only [morePeersState,branchState,nextPeerState]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),← entry_step]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · dsimp only [morePeersState,branchState]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact dec

theorem lookup_iteration {p : Placement} {base stop table : Word} {s : Machine} {j : Nat}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 87))
    (lt : j < 4) (ptr : s.regs.get? .x18 = some (entryAt table 1848 j))
    (count : s.regs.get? .x19 = some (remaining 4 j)) :
    let u := nextLookupState base (entryAt table 1848 j) (remaining 4 j) s
    let t := moreLookupsState base (remaining 4 (j+1)) u
    BodyReplay base stop s (nextLookupTrace base ++ moreLookupsTrace base) t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base (position (lookupPoint (j+1)))) ∧
      t.regs.get? .x18 = some (entryAt table 1848 (j+1)) ∧
      t.regs.get? .x19 = some (remaining 4 (j+1)) ∧ t.mem = s.mem := by
  let u := nextLookupState base (entryAt table 1848 j) (remaining 4 j) s
  obtain ⟨r,k⟩ := nextLookup_run region pc ptr count
  have dec : u.regs.get? .x19 = some (remaining 4 (j+1)) := by
    rw [← remaining_step lt, BitVec.sub_eq_add_neg]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨b,h⟩ := moreLookups_run (s := u) (fun t a e => region t (k.trans a) e) (read_put _ _ _) dec
  refine ⟨r.append b,k.trans h,?_,?_,?_,rfl⟩
  · have point : moreLookupsTarget (remaining 4 (j+1)) = position (lookupPoint (j+1)) := by
      unfold remaining
      rw [show 4 - (j+1) = 4 - j - 1 by omega]
      exact lookup_next lt
    rw [← point]
    exact read_put _ _ _
  · dsimp only [moreLookupsState,branchState,nextLookupState]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),← entry_step]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · dsimp only [moreLookupsState,branchState]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact dec

end Discv5.Timers.RISCV64
