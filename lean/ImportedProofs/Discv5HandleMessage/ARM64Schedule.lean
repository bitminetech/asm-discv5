import ImportedProofs.Discv5HandleMessage.ARM64Silent

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 720000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
def toBody (initial : State) (l : Layout) (offset : Nat) :=
  (headTrace initial.pc l ++ tagTrace initial.pc l offset) ++
    (fillTrace initial.pc (encodedArea l).base ++ [mark initial.pc 27])

def toDecoder (initial : State) (l : Layout) :=
  enterTrace initial.pc l ++ [mark initial.pc 33]

def toIdentifier (initial : State) (l : Layout) :=
  blankTrace initial.pc l.scratch.base ++
    (addressTrace initial.pc (row l 1) ++ [mark initial.pc 61])

def toHandler (initial : State) : Option Handler → List Access
  | none => routeTrace initial.pc none
  | some h => routeTrace initial.pc (some h) ++ invokeTrace initial.pc h

def afterRoot (initial : State) (l : Layout) : Decision → List Access
  | .malformed => decodeFailedTrace initial.pc
  | _ => decodeFailedTrace initial.pc ++ rootTrace initial.pc l

def afterField (initial : State) (l : Layout) : Decision → List Access
  | .missing => missingIdTrace initial.pc
  | .nested => kindTrace initial.pc (row l 1)
  | _ => fieldTrace initial.pc (row l 1)

def tailTrace (initial : State) (l : Layout) : Decision → List Access
  | .identified _ _ target =>
    toIdentifier initial l ++ toHandler initial target ++
      (match target with | none => [] | some h => joinTrace initial.pc h)
  | _ => []

def inspectedTrace (initial : State) (l : Layout) (decision : Decision) : List Access :=
  match decision with
  | .short | .malformed | .nonList => []
  | _ => lookupTrace initial.pc ++ afterField initial l decision ++ tailTrace initial l decision

/-- Native operations between callee invocations. No request bytes,
    peer keys or unused contents are read to construct this schedule. -/
def wrapper (initial : State) (l : Layout) (offset : Nat) (decision : Decision) :=
  match decision with
  | .short => shortTrace initial l
  | _ =>
    prologue initial ++ (toBody initial l offset ++ (toDecoder initial l ++
      (afterRoot initial l decision ++ (inspectedTrace initial l decision ++ finishTrace initial))))

theorem wrapper_limit (initial : State) (l : Layout) (offset : Nat) (decision : Decision) :
    (wrapper initial l offset decision).length ≤ 89 := by
  cases decision with
  | identified id xs target =>
    cases target with
    | none => exact of_decide_eq_true rfl
    | some h => cases h <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

end Discv5.HandleMessage.ARM64
