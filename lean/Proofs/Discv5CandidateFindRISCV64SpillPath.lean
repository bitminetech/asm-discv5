import Proofs.Discv5CandidateFindRISCV64Spills

noncomputable section

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Machine link pointer rightPointer)

def spillTrace (s : Machine) (base : Address) : Nat → List Event
  | 0 => []
  | n + 1 =>
    if h : n < 13 then
      spillTrace s base n ++ [.caller (observe (slotPC base n) (siteAt ⟨n + 1, by omega⟩) (slotAddress s n))]
    else spillTrace s base n

theorem spill_path {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (bound : n ≤ 13) :
    Replay base (link s) (allocation s base) (spillTrace s base n) (pushState p s base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have fit : n < 13 := by omega
    let j : Fin 48 := ⟨n + 1, by omega⟩
    have observedAddress : effectiveAddress (pushState p s base n) (siteAt j) = slotAddress s n := by
      have scalar := (spill_opcode n fit j rfl).2.2
      unfold effectiveAddress
      rw [scalar]
      change stackPointer (pushState p s base n) + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
      have sp : stackPointer (pushState p s base n) = (stack s).base := by
        unfold stackPointer
        rw [push_sp]
        rfl
      rw [sp]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    have next := spill_one entry n fit
    change Replay base (link s) (pushState p s base n)
      [.caller (observe (slotPC base n) (siteAt j) (effectiveAddress (pushState p s base n) (siteAt j)))]
      (pushState p s base (n + 1)) at next
    rw [observedAddress] at next
    simpa only [spillTrace, dif_pos fit] using (ih (by omega)).append next

end Discv5.CandidateFind.RISCV64
