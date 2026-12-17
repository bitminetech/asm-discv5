import Proofs.Discv5TimersRISCV64Restore
import ImportedProofs.Discv5Timers.RISCV64Inspect
import ImportedProofs.Discv5Timers.RISCV64Prime

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def savedTrace (initial : Machine) (base : Word) : List Access :=
  observed initial base (siteAt 0) :: spillTrace initial base 13

def localTrace (initial : Machine) (base work state : Word) (i : Input) : Op → List Access
  | .enter => savedTrace initial base ++ beginTrace base work
  | .check j => inspectTrace base (entryAt (state+233136) 152 j) i.now (i.request j)
  | .retire _ => request_endEvents base
  | .nextRequest _ => nextRequestTrace base ++ moreRequestsTrace base
  | .checkPing => alarmTrace base state
  | .armPing => pingDeadlineTrace base state ++ candidatesTrace base
  | .scan j => scanTrace base (state+2096) i j
  | .testPeer => noPeerTrace base
  | .ping _ => request_startEvents base
  | .allocation _ => request_startResultTrace base
  | .pending j => markTrace base (entryAt (state+2096) 448 j)
  | .checkRefresh => refreshGateTrace base state i
  | .armRefresh => refreshDeadlineTrace base state
  | .start => lookup_startEvents base
  | .lookups => lookupsTrace base
  | .advance _ => lookup_advanceEvents base
  | .nextLookup _ => nextLookupTrace base ++ moreLookupsTrace base
  | .leave => exitTrace initial base

theorem scan_length (base table : Word) (i : Input) (j : Nat) :
    (scanTrace base table i j).length ≤ 18 := by
  have guard : (eligibilityTrace base (entryAt table 448 j) (i.peer j)).length ≤ 8 := by
    unfold eligibilityTrace
    dsimp only
    split
    · split <;> exact of_decide_eq_true rfl
    · exact of_decide_eq_true rfl
  have choose : (preferenceTrace base table i j).length ≤ 5 := by
    unfold preferenceTrace
    cases oldest i j with
    | none => exact of_decide_eq_true rfl
    | some k =>
      dsimp only
      split <;> exact of_decide_eq_true rfl
  rw [scanTrace,List.length_append]
  change (seekTrace base table i j).length + 3 ≤ 18
  unfold seekTrace
  dsimp only
  split
  · rw [List.length_append]
    omega
  · omega

theorem local_length (initial : Machine) (base work state : Word) (i : Input) (op : Op) :
    (localTrace initial base work state i op).length ≤ 24 := by
  cases op with
  | check j =>
    simp only [localTrace,inspectTrace]
    split
    · exact of_decide_eq_true rfl
    · split <;> exact of_decide_eq_true rfl
  | scan j => exact Nat.le_trans (scan_length _ _ _ _) (by decide)
  | checkRefresh =>
    simp only [localTrace,refreshGateTrace]
    split <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

theorem local_bound (initial : Machine) (base work state : Word) (i : Input) (allocated : Bool) :
    ((route i allocated).flatMap (localTrace initial base work state i)).length ≤ 13392 := by
  have bound (ops : List Op) :
      (ops.flatMap (localTrace initial base work state i)).length ≤ 24 * ops.length := by
    induction ops with
    | nil => exact Nat.le_refl _
    | cons op ops ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have h := local_length initial base work state i op
      omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_left 24 (route_size i allocated))

end Discv5.Timers.RISCV64
