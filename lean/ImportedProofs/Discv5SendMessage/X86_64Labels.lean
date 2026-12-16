import ImportedProofs.Discv5SendMessage.X86_64Exit
import ImportedProofs.Discv5SendMessage.X86_64Origin

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)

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
def ivLabels (base : Address) (l : Layout) (initial : Cpu) : List Label :=
  [.body (firstTrace initial l.scratch.base),.body (ivTrace base (spillsArea l).base),.draw .iv 17]

def copyLabels (base : Address) (l : Layout) : List Label :=
  [.body (sourceTrace base (spillsArea l).base),.copy]

def findLabels (base : Address) (l : Layout) : List Label :=
  [.body (findTrace base (spillsArea l).base),.find]

def selectLabels (base : Address) : List Label :=
  [.body (event base 25 :: sessionBranchTrace base)]

def countLabels (base : Address) (l : Layout) (j : Nat) : List Label :=
  [.body (sequenceTrace base (l.slot j).base ++ stampTrace base (l.slot j).base l.scratch.base),
   .body (countTrace base (spillsArea l).base),.storeBE]

def sessionLabels (base : Address) (l : Layout) (j : Nat) : List Label :=
  countLabels base l j ++
    [.body (suffixTrace base (spillsArea l).base),.draw .suffix 41,.body (matchedTrace base (spillsArea l).base)]

def keyLabels (base : Address) (l : Layout) : List Label :=
  [.body (nonceTrace base (spillsArea l).base),.draw .nonce 50,.body (keyTrace base (spillsArea l).base),.draw .key 54]

def probeLabels (base : Address) (l : Layout) : List Label :=
  keyLabels base l ++ [.body (probeHeaderTrace base l.scratch.base),.body (probeTrace base (spillsArea l).base),
    .draw .message 62,.body (unmatchedTrace base (spillsArea l).base)]

def frontLabels (base : Address) (l : Layout) (initial : Cpu) : List Label :=
  ivLabels base l initial ++ copyLabels base l ++ findLabels base l ++ selectLabels base

def branchLabels (base : Address) (l : Layout) : Option Nat → List Label
  | none => probeLabels base l
  | some j => sessionLabels base l j

def encodeLabels (base : Address) (l : Layout) : List Label :=
  [.body (outputHeaderTrace base l.scratch.base ++ encodeTrace base (spillsArea l).base),.encode,.body (statusTrace base)]

def sendLabels (base : Address) (l : Layout) : List Label :=
  [.body (sendTrace base (spillsArea l).base),.send]

def queueLabels (base : Address) (l : Layout) (i : Input) : List Label :=
  if (material i).message.size ≤ 1193 then sendLabels base l else []

def labels (base : Address) (l : Layout) (initial : Cpu) (i : Input) :=
  frontLabels base l initial ++ branchLabels base l (selected i) ++ encodeLabels base l ++
    queueLabels base l i ++ [.body (returnTrace initial)]

/-- Evidence extracted from a serial execution. In particular the child
    observations are those of the actual checked runs at the call sites. -/
inductive Observed (c : Context l i code) (initial : Cpu) : Label → Event → Prop where
  | body {xs ys} (eq : xs = ys) : Observed c initial (.body xs) (.body ys)
  | draw {s child t d next e} (call : DrawCall s child l d initial.rip next code)
      (loan : PacketEncode.Delegation (SendMessage.scope l code)
        (Random.X86_64.scope (childPC initial.rip .random) c.bind.sha child))
      (run : Step c .random child e t) : Observed c initial (.draw d next) e
  | copy {s child t e} (call : FieldCall s child l .copy initial.rip 21 code)
      (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
      (run : Step c .copy child e t) : Observed c initial .copy e
  | find {s child t e} (call : FieldCall s child l .find initial.rip 25 code)
      (args : FindArgs child l) (front : Front l i (byteView initial.mem) (byteView s.mem))
      (run : Step c .find child e t) : Observed c initial .find e
  | storeBE {s child t e value} (call : FieldCall s child l .storeBE initial.rip 37 code)
      (args : FieldArgs child l.nonce.base value 4)
      (run : Step c .storeBE child e t) : Observed c initial .storeBE e
  | encode {child t e}
      (target : child.rip = childPC initial.rip .encode)
      (run : Step c .encode child e t) : Observed c initial .encode e
  | send {s child t e m} (call : FieldCall s child l .send initial.rip 79 code)
      (args : SendArgs child l) (encoded : Dispatch l i m (byteView s.mem) 0)
      (run : Step c .send child e t) : Observed c initial .send e

inductive Recorded (c : Context l i code) (initial : Cpu) : List Label → List Event → Prop where
  | nil : Recorded c initial [] []
  | cons {a b xs ys} (head : Observed c initial a b) (tail : Recorded c initial xs ys) :
      Recorded c initial (a :: xs) (b :: ys)

variable {c : Context l i code} {initial : Cpu}

theorem Recorded.append {ls bs xs ys}
    (a : Recorded c initial ls xs) (b : Recorded c initial bs ys) :
    Recorded c initial (ls ++ bs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

end Discv5.SendMessage.X86_64
