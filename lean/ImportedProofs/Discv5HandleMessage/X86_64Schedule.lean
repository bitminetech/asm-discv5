import ImportedProofs.Discv5HandleMessage.X86_64Silent

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 720000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


def toBody (initial : Cpu) (l : Layout) (offset : Nat) :=
  (headTrace initial.rip l ++ tagTrace initial.rip l offset) ++
    (fillTrace initial.rip (encodedArea l).base ++ [⟨sitePC initial.rip 22,5,none,some ((stack initial).base-8,8)⟩])

def toDecoder (initial : Cpu) (l : Layout) :=
  enterTrace initial.rip l ++ [⟨sitePC initial.rip 26,5,none,some ((stack initial).base-8,8)⟩]

def toIdentifier (initial : Cpu) (l : Layout) :=
  blankTrace initial.rip l.scratch.base ++
    (addressTrace initial.rip (row l 1) ++ [⟨sitePC initial.rip 50,5,none,some ((stack initial).base-8,8)⟩])

def toHandler (initial : Cpu) : Option Handler → List Access
  | none => routeTrace initial.rip none
  | some h => routeTrace initial.rip (some h) ++ invokeTrace initial.rip (stack initial).base h

def afterRoot (initial : Cpu) (l : Layout) : Decision → List Access
  | .malformed => decodeFailedTrace initial.rip
  | _ => decodeFailedTrace initial.rip ++ rootTrace initial.rip l

def afterField (initial : Cpu) (l : Layout) : Decision → List Access
  | .missing => missingIdTrace initial.rip
  | .nested => kindTrace initial.rip (row l 1)
  | _ => fieldTrace initial.rip (row l 1)

def tailTrace (initial : Cpu) (l : Layout) : Decision → List Access
  | .identified _ _ target =>
    toIdentifier initial l ++ toHandler initial target ++
      (match target with | none => [] | some h => joinTrace initial.rip h)
  | _ => []

def inspectedTrace (initial : Cpu) (l : Layout) (decision : Decision) : List Access :=
  match decision with
  | .short | .malformed | .nonList => []
  | _ => lookupTrace initial.rip (stack initial).base ++ afterField initial l decision ++ tailTrace initial l decision

/-- Native operations between callee invocations. No request bytes,
    peer keys or unused contents are read to construct this schedule. -/
def wrapper (initial : Cpu) (l : Layout) (offset : Nat) (decision : Decision) :=
  match decision with
  | .short => shortTrace initial l
  | _ =>
    prologue initial ++ (toBody initial l offset ++ (toDecoder initial l ++
      (afterRoot initial l decision ++ (inspectedTrace initial l decision ++ finishTrace initial))))

theorem wrapper_limit (initial : Cpu) (l : Layout) (offset : Nat) (decision : Decision) :
    (wrapper initial l offset decision).length ≤ 79 := by
  cases decision with
  | identified id xs target =>
    cases target with
    | none => exact of_decide_eq_true rfl
    | some h => cases h <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

end Discv5.HandleMessage.X86_64
