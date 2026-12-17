import Proofs.Discv5TimersX86_64Restore
import ImportedProofs.Discv5Timers.X86_64Inspect
import ImportedProofs.Discv5Timers.X86_64Prime

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def savedTrace (initial : Cpu) : List Access :=
  prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩)]

def localTrace (initial : Cpu) (work state : Word) (i : Input) : Op → List Access
  | .enter => savedTrace initial ++ beginTrace initial.rip work
  | .check j => inspectTrace initial.rip (entryAt (state+233136) 152 j) i.now (i.request j)
  | .retire _ => request_endEvents initial.rip (stack initial).base
  | .nextRequest _ => requestLoopTrace initial.rip
  | .checkPing => alarmTrace initial.rip state
  | .armPing => pingDeadlineTrace initial.rip state ++ candidatesTrace initial.rip
  | .scan j => scanTrace initial.rip (state+2096) i j
  | .testPeer => noPeerTrace initial.rip
  | .ping _ => request_startEvents initial.rip (stack initial).base
  | .allocation _ => request_startResultTrace initial.rip
  | .pending j => markTrace initial.rip (entryAt (state+2096) 448 j)
  | .checkRefresh => refreshGateTrace initial.rip state i
  | .armRefresh => refreshDeadlineTrace initial.rip state
  | .start => lookup_startEvents initial.rip (stack initial).base
  | .lookups => lookupsTrace initial.rip
  | .advance _ => lookup_advanceEvents initial.rip (stack initial).base
  | .nextLookup _ => lookupLoopTrace initial.rip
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

theorem local_length (initial : Cpu) (work state : Word) (i : Input) (op : Op) :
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

theorem local_bound (initial : Cpu) (work state : Word) (i : Input) (allocated : Bool) :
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

end Discv5.Timers.X86_64
