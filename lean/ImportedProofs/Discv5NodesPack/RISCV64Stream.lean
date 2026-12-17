import ImportedProofs.Discv5NodesPack.RISCV64Begin

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

abbrev Driver (p : Placement) (l : Layout) (code : Address → Prop) (R : Request) (I : Input) :=
  ∀ n, SendMessage.RISCV64.Context p l (feed I R n) (Reply.loan l (NodesSend.loan l (loan l code)))

abbrev RecordTrace := List Discv5.Model.ResultRecord.RISCV64.Observation

inductive Event where
  | body (xs : List Access)
  | inspect (xs : List Access) (callee : RecordTrace) (ys : List Access)
  | send (xs : List Access) (callee : NodesSend.RISCV64.Trace)

def localTrace (base : Address) (initial : Machine) : Local → List Access
  | .enter => (startTrace base initial)
  | .beginGroup => beginGroupTrace base
  | .atEnd => selectTrace base
  | .count => countTrace base
  | .repeat => repeatTrace base
  | .finish => resultTrace base ++ exitTrace initial base

def recordTrace (base : Address) (l : Layout) (index : Nat) :=
  selectTrace base ++ readTrace base l.scratch.base (BitVec.ofNat 64 index) ++
    recordEvents base

def continueTrace (base : Address) (accept : Bool) :=
  limitTrace base ++ if accept then nextTrace base else []

def emitTrace (base : Address) :=
  sendEvents base

inductive Step (base : Address) (c : Driver p l code R I) (initial : Machine) :
    NodesPack.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial part).length) :
      Step base c initial (.localOps part) s (.body xs) t
  | inspect {s u v t j rec accept xs ys zs}
      (path : BodyReplay base (link initial) s xs u)
      (pre : xs.length = (recordTrace base l j).length)
      (record : Discv5.Requirements.ResultRecord.RISCV64.Completed u v ys)
      (tail : BodyReplay base (link initial) v zs t)
      (post : zs.length = (continueTrace base accept).length) :
      Step base c initial (.read j rec accept) s (.inspect xs ys zs) t
  | send {s u t n g xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (emitTrace base).length)
      (child : NodesSend.RISCV64.Execution (childPC base .send) (c n) u ys t) :
      Step base c initial (.emit n g) s (.send xs ys) t

def Execution (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) :=
  Chain (Step base c initial) (script flag R) initial

def Reached (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) :=
  NodesPack.Prefix (Step base c initial) (script flag R) initial

end Discv5.NodesPack.RISCV64
