import Proofs.Discv5TimersARM64Restore
import ImportedProofs.Discv5Timers.ARM64Inspect
import ImportedProofs.Discv5Timers.ARM64Prime

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open Discv5.Bucket.ARM64 (setupTrace)

def savedTrace (initial : State) : List Access :=
  setupTrace initial

def localTrace (initial : State) (work state : Word) (i : Input) : Op → List Access
  | .enter => savedTrace initial ++ beginTrace initial.pc work
  | .check j => inspectTrace initial.pc (entryAt (state+233136) 152 j) i.now (i.request j)
  | .retire _ => request_endEvents initial.pc
  | .nextRequest _ => requestLoopTrace initial.pc
  | .checkPing => alarmTrace initial.pc state
  | .armPing => pingDeadlineTrace initial.pc state ++ candidatesTrace initial.pc
  | .scan j => scanTrace initial.pc (state+2096) i j
  | .testPeer => noPeerTrace initial.pc
  | .ping _ => request_startEvents initial.pc
  | .allocation _ => request_startResultTrace initial.pc
  | .pending j => markTrace initial.pc (entryAt (state+2096) 448 j)
  | .checkRefresh => refreshGateTrace initial.pc state i
  | .armRefresh => refreshDeadlineTrace initial.pc state
  | .start => lookup_startEvents initial.pc
  | .lookups => lookupsTrace initial.pc
  | .advance _ => lookup_advanceEvents initial.pc
  | .nextLookup _ => lookupLoopTrace initial.pc
  | .leave => finishTrace initial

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

theorem local_length (initial : State) (work state : Word) (i : Input) (op : Op) :
    (localTrace initial work state i op).length ≤ 24 := by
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

theorem local_bound (initial : State) (work state : Word) (i : Input) (allocated : Bool) :
    ((route i allocated).flatMap (localTrace initial work state i)).length ≤ 13392 := by
  have bound (ops : List Op) :
      (ops.flatMap (localTrace initial work state i)).length ≤ 24 * ops.length := by
    induction ops with
    | nil => exact Nat.le_refl _
    | cons op ops ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have h := local_length initial work state i op
      omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_left 24 (route_size i allocated))

end Discv5.Timers.ARM64
