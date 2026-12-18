import ImportedProofs.Discv5HandleMessage.RISCV64Issue
import ImportedProofs.Discv5HandleMessage.Itinerary
import ImportedProofs.Discv5HandleMessage.RISCV64Determinacy
import ImportedProofs.Discv5HandleMessage.RISCV64Serial
import ImportedProofs.Discv5HandleMessage.RISCV64ParserStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}

structure Driver (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (d : SendMessage.Input)
    (b : Directory) (initial : Machine) where
  pl : Rlp.Baseline.Placement
  access : Crypto.Baseline.Authority
  layout : TranslatedMemory
  ram : Address → Prop
  cpu : Machine → CPU
  peers : List (List (PeerWrite layout ram))
  child : Handler → Address
  select : ∀ (id : ByteArray) (xs : List Item) (h : Handler) (t : Machine),
    HandlerDriver p (childPC base (callee h)) (childLayout l (child h)) (ramView p initial) d b id xs code t h

noncomputable def selectedService (c : Driver p base l code d b initial)
    (id : ByteArray) (xs : List Item) (h : Handler) (t : Machine) : Service (HandlerTrace h) :=
  service p (childPC base (callee h)) (childLayout l (c.child h)) (ramView p initial) d b id xs code t h (c.select id xs h t)

inductive Event where
  | native (ops : List Access)
  | copy (ops : List Copy.RISCV64.Access)
  | decoder (ops : List instruction)
  | field (ops : List Discv5.Model.MsgField.RISCV64.Observation)
  | handler (h : Handler) (ops : HandlerTrace h)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

/-- The local cut points fix the number of retired instructions. Each
    observed row and every intermediate machine state comes from replay. -/
inductive Step (c : Driver p base l code d b initial) :
    Part Access → Machine → Event → Machine → Prop where
  | native {s t ops actual}
      (path : BodyReplay base (link initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) : Step c (.native ops) s (.native actual) t
  | copy {s t ys payload dst src n} (path : Copy.RISCV64.Call (childPC base .copy) s t ys) :
      Step c (.copy payload dst src n) s (.copy ys) t
  | decoder {s t ys} (body : ByteArray)
      (path : NativeParser c.layout c.ram s c.peers ys t) :
      Step c (.decode body) s (.decoder ys) t
  | field {s t ys fields} (path : Discv5.Requirements.MsgField.RISCV64.Completed s t ys) :
      Step c (.field fields) s (.field ys) t
  | handler {id xs h s t ys} (path : (selectedService c id xs h s).run ys t) :
      Step c (.handle id xs h) s (.handler h ys) t

def dispatchParts (base : Address) (id : ByteArray)
    (xs : List Item) : Option Handler → List (Part Access)
  | none => [.native (toHandler base none)]
  | some h => [.native (toHandler base (some h)),.handle id xs h,.native (joinTrace base h)]

def idParts (base : Address) (l : Layout) (body : ByteArray) : Decision → List (Part Access)
  | .identified id xs target =>
      .native (toIdentifier base l) :: .copy false (l.scratch.base+64) (idSource l body) id.size :: dispatchParts base id xs target
  | _ => []

def fieldParts (base : Address) (l : Layout) (body : ByteArray) (outcome : Decision) :
    List (Part Access) :=
  match outcome with
  | .short | .malformed | .nonList => []
  | _ => .native (lookupTrace base) :: .field (rootFields body) ::
      .native (afterField base l outcome) :: idParts base l body outcome

def headParts (base : Address) (initial : Machine) (l : Layout) (offset : Nat) (body : ByteArray)
    (outcome : Decision) : List (Part Access) :=
  [.native (prologue base initial),.native (toBody base l offset),
    .copy true ((encodedArea l).base+24) (inputStart l offset+1) body.size,
    .native (toDecoder base l),.decode body,.native (afterRoot base l outcome)]

def parts (base : Address) (initial : Machine) (l : Layout) (offset : Nat) (body : ByteArray)
    (outcome : Decision) : List (Part Access) :=
  match outcome with
  | .short => [.native (shortTrace base initial l)]
  | _ => headParts base initial l offset body outcome ++ fieldParts base l body outcome ++ [.native (exitTrace initial base)]

def Execution (c : Driver p base l code d b initial) (plaintext : ByteArray) (offset : Nat) :=
  Chain (Step c) (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial

theorem parts_local (outcome : Decision) :
    (parts base initial l offset body outcome).flatMap Part.localOps =
      wrapper base initial l offset outcome := by
  cases outcome with
  | identified id xs target =>
    cases target <;> simp only [parts,headParts,fieldParts,idParts,dispatchParts,wrapper,inspectedTrace,
      tailTrace,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.localOps,
      List.nil_append,List.append_nil,List.append_assoc]
  | _ => simp only [parts,headParts,fieldParts,idParts,wrapper,inspectedTrace,tailTrace,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.localOps,List.nil_append,
      List.append_nil,List.append_assoc]

end Discv5.HandleMessage.RISCV64
