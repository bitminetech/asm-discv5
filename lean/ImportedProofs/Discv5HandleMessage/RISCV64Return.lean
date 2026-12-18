import Proofs.Discv5HandleMessageRISCV64Unique

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {s t : Machine} {base : Address}
variable {stop : Address} {u : Machine} {xs ys : List Access}

open Discv5.LogDistance.RISCV64 (Site)


theorem BodyReplay.split_at (left : BodyReplay base stop s xs t) (n : Nat) (size : n ≤ xs.length) :
    ∃ mid, BodyReplay base stop s (xs.take n) mid ∧ BodyReplay base stop mid (xs.drop n) t := by
  induction left generalizing n with
  | done =>
    have : n = 0 := by simp_all
    subst n
    exact ⟨_,.done _,.done _⟩
  | next site member pc inside fetched decoded retired tail ih =>
    cases n with
    | zero =>
      rw [List.take_zero,List.drop_zero]
      exact ⟨_,.done _,.next site member pc inside fetched decoded retired tail⟩
    | succ n =>
      obtain ⟨mid,head,rest⟩ := ih n (Nat.le_of_succ_le_succ size)
      exact ⟨mid,.next site member pc inside fetched decoded retired head,rest⟩

theorem BodyReplay.return_length (left : BodyReplay base stop s xs t)
    (right : BodyReplay base stop s ys u) (last : t.regs.get? .PC = some stop) : ys.length ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro more
  obtain ⟨mid,head,rest⟩ := right.split_at xs.length (by omega)
  have len : xs.length = (ys.take xs.length).length := by rw [List.length_take]; omega
  obtain ⟨e,_⟩ := left.segment_unique head len
  subst mid
  have positive : 0 < (ys.drop xs.length).length := by rw [List.length_drop]; omega
  generalize ys.drop xs.length = zs at rest positive
  cases rest with
  | done => contradiction
  | next site member pc inside fetched decoded retired _ => exact inside (Option.some.inj (pc.symm.trans last))

theorem BodyReplay.return_unique (left : BodyReplay base stop s xs t)
    (right : BodyReplay base stop s ys u) (atLeft : t.regs.get? .PC = some stop) (atRight : u.regs.get? .PC = some stop) :
    t = u ∧ xs = ys :=
  left.segment_unique right (Nat.le_antisymm (right.return_length left atRight)
    (left.return_length right atLeft))

end Discv5.HandleMessage.RISCV64
