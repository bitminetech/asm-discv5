import ImportedProofs.Discv5SendMessage.ARM64Exit
import ImportedProofs.Discv5SendMessage.ARM64Origin

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)

inductive Label where
  | body (trace : List Access)
  | draw (site : DrawSite) (next : Site)
  | copy
  | find
  | storeBE
  | encode
  | send

/-- Public instruction addresses and operands of the wrapper. The
    nested labels name the concrete ABI boundary of each call. -/
def ivLabels (base : Address) (l : Layout) (initial : State) : List Label :=
  [.body (firstTrace initial l.scratch.base),.body (ivTrace base),.draw .iv 19]

def copyLabels (base : Address) : List Label :=
  [.body (sourceTrace base),.copy]

def findLabels (base : Address) : List Label :=
  [.body (findTrace base),.find]

def selectLabels (base : Address) : List Label :=
  [.body (mark base 27 :: sessionBranchTrace base)]

def countLabels (base : Address) (l : Layout) (j : Nat) : List Label :=
  [.body (sequenceTrace base (l.slot j).base ++ stampTrace base (l.slot j).base l.scratch.base),
   .body (countTrace base),.storeBE]

def sessionLabels (base : Address) (l : Layout) (j : Nat) : List Label :=
  countLabels base l j ++
    [.body (suffixTrace base),.draw .suffix 43,.body (matchedTrace base)]

def keyLabels (base : Address) : List Label :=
  [.body (nonceTrace base),.draw .nonce 51,.body (keyTrace base),.draw .key 56]

def probeLabels (base : Address) (l : Layout) : List Label :=
  keyLabels base ++ [.body (probeHeaderTrace base l.scratch.base),.body (probeTrace base),
    .draw .message 68,.body (unmatchedTrace base)]

def frontLabels (base : Address) (l : Layout) (initial : State) : List Label :=
  ivLabels base l initial ++ copyLabels base ++ findLabels base ++ selectLabels base

def branchLabels (base : Address) (l : Layout) : Option Nat → List Label
  | none => probeLabels base l
  | some j => sessionLabels base l j

def encodeLabels (base : Address) (l : Layout) : List Label :=
  [.body (outputHeaderTrace base l.scratch.base ++ encodeTrace base),.encode,.body (statusTrace base)]

def sendLabels (base : Address) : List Label :=
  [.body (sendTrace base),.send]

def queueLabels (base : Address) (i : Input) : List Label :=
  if (material i).message.size ≤ 1193 then sendLabels base else []

def labels (base : Address) (l : Layout) (initial : State) (i : Input) :=
  frontLabels base l initial ++ branchLabels base l (selected i) ++ encodeLabels base l ++
    queueLabels base i ++ [.body (returnTrace initial)]

/-- Evidence extracted from a serial execution. In particular the child
    observations are those of the actual checked runs at the call sites. -/
inductive Observed (c : Context l i code) (initial : State) : Label → Event → Prop where
  | body {xs ys} (eq : xs = ys) : Observed c initial (.body xs) (.body ys)
  | draw {s child t d next e} (call : DrawCall s child l d initial.pc next code)
      (loan : PacketEncode.Delegation (SendMessage.scope l code)
        (Random.ARM64.scope (childPC initial.pc .random) c.bind.sha c.bind.copy child))
      (run : Step c .random child e t) : Observed c initial (.draw d next) e
  | copy {s child t e} (call : FieldCall s child l .copy initial.pc 23 code)
      (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
      (run : Step c .copy child e t) : Observed c initial .copy e
  | find {s child t e} (call : FieldCall s child l .find initial.pc 27 code)
      (args : FindArgs child l) (front : Front l i initial.mem s.mem)
      (run : Step c .find child e t) : Observed c initial .find e
  | storeBE {s child t e value} (call : FieldCall s child l .storeBE initial.pc 39 code)
      (args : FieldArgs child l.nonce.base value 4)
      (run : Step c .storeBE child e t) : Observed c initial .storeBE e
  | encode {child t e}
      (target : child.pc = childPC initial.pc .encode)
      (run : Step c .encode child e t) : Observed c initial .encode e
  | send {s child t e m} (call : FieldCall s child l .send initial.pc 85 code)
      (args : SendArgs child l) (encoded : Dispatch l i m s.mem 0)
      (run : Step c .send child e t) : Observed c initial .send e

inductive Recorded (c : Context l i code) (initial : State) : List Label → List Event → Prop where
  | nil : Recorded c initial [] []
  | cons {a b xs ys} (head : Observed c initial a b) (tail : Recorded c initial xs ys) :
      Recorded c initial (a :: xs) (b :: ys)

variable {c : Context l i code} {initial : State}

theorem Recorded.append {ls bs xs ys}
    (a : Recorded c initial ls xs) (b : Recorded c initial bs ys) :
    Recorded c initial (ls ++ bs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

end Discv5.SendMessage.ARM64
