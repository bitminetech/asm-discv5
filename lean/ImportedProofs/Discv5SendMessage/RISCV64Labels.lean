import ImportedProofs.Discv5SendMessage.RISCV64Exit
import ImportedProofs.Discv5SendMessage.RISCV64Origin

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

inductive Label where
  | body (trace : List Access)
  | draw (site : DrawSite) (next : SiteIndex)
  | copy
  | find
  | storeBE
  | encode
  | send

/-- Public instruction addresses and operands of the wrapper. The
    nested labels name the concrete ABI boundary of each call. -/
def ivLabels (base : Address) (l : Layout) (initial : Machine) : List Label :=
  [.body (firstTrace base initial l.scratch.base),.body (ivTrace base),.draw .iv 24]

def copyLabels (base : Address) : List Label :=
  [.body (sourceTrace base),.copy]

def findLabels (base : Address) : List Label :=
  [.body (findTrace base),.find]

def selectLabels (base : Address) : List Label :=
  [.body (mark base 32 :: sessionBranchTrace base)]

def countLabels (base : Address) (l : Layout) (j : Nat) : List Label :=
  [.body (sequenceTrace base (l.slot j).base ++ stampTrace base (l.slot j).base l.scratch.base),
   .body (countTrace base),.storeBE]

def sessionLabels (base : Address) (l : Layout) (j : Nat) : List Label :=
  countLabels base l j ++
    [.body (suffixTrace base),.draw .suffix 48,.body (matchedTrace base)]

def keyLabels (base : Address) : List Label :=
  [.body (nonceTrace base),.draw .nonce 57,.body (keyTrace base),.draw .key 63]

def probeLabels (base : Address) (l : Layout) : List Label :=
  keyLabels base ++ [.body (probeHeaderTrace base l.scratch.base),.body (probeTrace base),
    .draw .message 76,.body (unmatchedTrace base)]

def frontLabels (base : Address) (l : Layout) (initial : Machine) : List Label :=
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

def labels (base : Address) (l : Layout) (initial : Machine) (i : Input) :=
  frontLabels base l initial ++ branchLabels base l (selected i) ++ encodeLabels base l ++
    queueLabels base i ++ [.body (returnTrace initial base)]

/-- Evidence extracted from a serial execution. In particular the child
    observations are those of the actual checked runs at the call sites. -/
inductive Observed (c : Context p l i code) (initial : Machine) : Label → Event → Prop where
  | body {xs ys} (eq : xs = ys) : Observed c initial (.body xs) (.body ys)
  | draw {s child t d next e} (call : DrawCall p s child l d c.base next code)
      (loan : ∃ cpu, Random.RISCV64.Boundary (drawView p l code c.bind.linked cpu) p.ordinary
        c.bind.copy c.bind.linked cpu child ∧
        ∀ q, drawBacking p c.bind.linked cpu q → ∃ u, privateArea l u ∧ p.physical u = q)
      (run : Step c .random child e t) : Observed c initial (.draw d next) e
  | copy {s child t e} (call : FieldCall p s child l .copy c.base 28 code)
      (args : FieldArgs child l.outgoingId.base l.sourceId.base 32)
      (run : Step c .copy child e t) : Observed c initial .copy e
  | find {s child t e} (call : FieldCall p s child l .find c.base 32 code)
      (args : FindArgs child l) (front : Front l i (ramView p initial) (ramView p s))
      (run : Step c .find child e t) : Observed c initial .find e
  | storeBE {s child t e value} (call : FieldCall p s child l .storeBE c.base 44 code)
      (args : FieldArgs child l.nonce.base value 4)
      (run : Step c .storeBE child e t) : Observed c initial .storeBE e
  | encode {child t e}
      (target : link child = sitePC c.base 93)
      (run : Step c .encode child e t) : Observed c initial .encode e
  | send {s child t e m} (call : FieldCall p s child l .send c.base 97 code)
      (args : SendArgs child l) (encoded : Dispatch l i m (ramView p s) 0)
      (run : Step c .send child e t) : Observed c initial .send e

inductive Recorded (c : Context p l i code) (initial : Machine) : List Label → List Event → Prop where
  | nil : Recorded c initial [] []
  | cons {a b xs ys} (head : Observed c initial a b) (tail : Recorded c initial xs ys) :
      Recorded c initial (a :: xs) (b :: ys)

variable {c : Context p l i code} {initial : Machine}

theorem Recorded.append {ls bs xs ys}
    (a : Recorded c initial ls xs) (b : Recorded c initial bs ys) :
    Recorded c initial (ls ++ bs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

end Discv5.SendMessage.RISCV64
