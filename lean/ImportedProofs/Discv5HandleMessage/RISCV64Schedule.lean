import ImportedProofs.Discv5HandleMessage.RISCV64Silent

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 720000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


def toBody (base : Address) (l : Layout) (offset : Nat) :=
  (headTrace base l ++ tagTrace base l offset) ++
    (fillTrace base (encodedArea l).base ++ [mark base 36])

def toDecoder (base : Address) (l : Layout) :=
  enterTrace base l ++ [mark base 44]

def toIdentifier (base : Address) (l : Layout) :=
  blankTrace base l.scratch.base ++
    (addressTrace base (row l 1) ++ [mark base 74])

def toHandler (base : Address) : Option Handler → List Access
  | none => routeTrace base none
  | some h => routeTrace base (some h) ++ invokeTrace base h

def afterRoot (base : Address) (l : Layout) : Decision → List Access
  | .malformed => decodeFailedTrace base
  | _ => decodeFailedTrace base ++ rootTrace base l

def afterField (base : Address) (l : Layout) : Decision → List Access
  | .missing => missingIdTrace base
  | .nested => kindTrace base (row l 1)
  | _ => fieldTrace base (row l 1)

def tailTrace (base : Address) (l : Layout) : Decision → List Access
  | .identified _ _ target =>
    toIdentifier base l ++ toHandler base target ++
      (match target with | none => [] | some h => joinTrace base h)
  | _ => []

def inspectedTrace (base : Address) (l : Layout) (decision : Decision) : List Access :=
  match decision with
  | .short | .malformed | .nonList => []
  | _ => lookupTrace base ++ afterField base l decision ++ tailTrace base l decision

/-- Native operations between callee invocations. No request bytes,
    peer keys or unused contents are read to construct this schedule. -/
def wrapper (base : Address) (initial : Machine) (l : Layout) (offset : Nat) (decision : Decision) :=
  match decision with
  | .short => shortTrace base initial l
  | _ =>
    prologue base initial ++ (toBody base l offset ++ (toDecoder base l ++
      (afterRoot base l decision ++ (inspectedTrace base l decision ++ exitTrace initial base))))

private theorem inspected_limit (base : Address) (l : Layout) (decision : Decision) :
    (inspectedTrace base l decision).length ≤ 34 := by
  have fixed : (toIdentifier base l).length = 10 := rfl
  have lookup : (lookupTrace base).length = 3 := rfl
  have checked : (fieldTrace base (row l 1)).length = 8 := rfl
  cases decision with
  | identified id xs target =>
    simp only [inspectedTrace,afterField,tailTrace,List.length_append,fixed,lookup,checked]
    cases target with
    | none => exact of_decide_eq_true rfl
    | some h => cases h <;> exact of_decide_eq_true rfl
  | _ => exact of_decide_eq_true rfl

theorem wrapper_limit (base : Address) (initial : Machine) (l : Layout) (offset : Nat) (decision : Decision) :
    (wrapper base initial l offset decision).length ≤ 110 := by
  have start : (prologue base initial).length = 14 := rfl
  have first : (toBody base l offset).length = 23 := rfl
  have second : (toDecoder base l).length = 8 := rfl
  have last : (exitTrace initial base).length = 15 := rfl
  have root : (afterRoot base l decision).length ≤ 9 := by
    cases decision <;> exact of_decide_eq_true rfl
  have bound := inspected_limit base l decision
  unfold wrapper
  split
  · rw [short_length]; decide
  · simp only [List.length_append,start,first,second,last]
    omega

end Discv5.HandleMessage.RISCV64
