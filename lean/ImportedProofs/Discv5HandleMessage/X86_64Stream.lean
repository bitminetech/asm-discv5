import ImportedProofs.Discv5HandleMessage.X86_64Issue
import ImportedProofs.Discv5HandleMessage.Itinerary
import ImportedProofs.Discv5HandleMessage.X86_64Determinacy
import ImportedProofs.Discv5HandleMessage.X86_64ParserStep

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}

structure Driver (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop) (d : SendMessage.Input)
    (b : Directory) (initial : Cpu) where
  pl : Rlp.Baseline.Placement
  access : Crypto.Baseline.Authority
  child : Handler → Address
  select : ∀ (id : ByteArray) (xs : List Item) (h : Handler) (t : Cpu),
    HandlerDriver (childLayout l (child h)) (byteView initial.mem) d b id xs code t h

noncomputable def selectedService (c : Driver auth l code d b initial)
    (id : ByteArray) (xs : List Item) (h : Handler) (t : Cpu) : Service (HandlerTrace h) :=
  service auth (childLayout l (c.child h)) (byteView initial.mem) d b id xs code t h (c.select id xs h t)

inductive Event where
  | native (ops : List Access)
  | copy (ops : List Copy.X86_64.Observation)
  | decoder (ops : List Rlp.Baseline.Event)
  | field (ops : List Discv5.Model.MsgField.X86_64.Observation)
  | handler (h : Handler) (ops : HandlerTrace h)

def Event.localOps : Event → List Access
  | .native ops => ops
  | _ => []

/-- The local cut points fix the number of retired instructions. Each
    observed row and every intermediate machine state comes from replay. -/
inductive Step (c : Driver auth l code d b initial) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {s t ops actual}
      (path : Replay initial.rip (continuation initial) s actual t)
      (len : actual.length = List.length (α := Access) ops) : Step c (.native ops) s (.native actual) t
  | copy {s t ys payload dst src n} (path : Copy.X86_64.Completed s t ys) :
      Step c (.copy payload dst src n) s (.copy ys) t
  | decoder {s t ys} {body : ByteArray}
      (path : RLPDecode.X86.target.run c.pl c.access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) s = some (t,ys)) :
      Step c (.decode body) s (.decoder ys) t
  | field {s t ys fields} (path : Discv5.Requirements.MsgField.X86_64.Completed s t ys) :
      Step c (.field fields) s (.field ys) t
  | handler {id xs h s t ys} (path : (selectedService c id xs h s).run ys t) :
      Step c (.handle id xs h) s (.handler h ys) t

def dispatchParts (initial : Cpu) (id : ByteArray)
    (xs : List Item) : Option Handler → List (Part Access)
  | none => [.native (toHandler initial none)]
  | some h => [.native (toHandler initial (some h)),.handle id xs h,.native (joinTrace initial.rip h)]

def idParts (initial : Cpu) (l : Layout) (body : ByteArray) : Decision → List (Part Access)
  | .identified id xs target =>
      .native (toIdentifier initial l) :: .copy false (l.scratch.base+64) (idSource l body) id.size :: dispatchParts initial id xs target
  | _ => []

def fieldParts (initial : Cpu) (l : Layout) (body : ByteArray) (outcome : Decision) :
    List (Part Access) :=
  match outcome with
  | .short | .malformed | .nonList => []
  | _ => .native (lookupTrace initial.rip (stack initial).base) :: .field (rootFields body) ::
      .native (afterField initial l outcome) :: idParts initial l body outcome

def headParts (initial : Cpu) (l : Layout) (offset : Nat) (body : ByteArray)
    (outcome : Decision) : List (Part Access) :=
  [.native (prologue initial),.native (toBody initial l offset),
    .copy true ((encodedArea l).base+24) (inputStart l offset+1) body.size,
    .native (toDecoder initial l),.decode body,.native (afterRoot initial l outcome)]

def parts (initial : Cpu) (l : Layout) (offset : Nat) (body : ByteArray)
    (outcome : Decision) : List (Part Access) :=
  match outcome with
  | .short => [.native (shortTrace initial l)]
  | _ => headParts initial l offset body outcome ++ fieldParts initial l body outcome ++ [.native (finishTrace initial)]

def Execution (c : Driver auth l code d b initial) (plaintext : ByteArray) (offset : Nat) :=
  Chain (Step c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial

theorem parts_local (outcome : Decision) :
    (parts initial l offset body outcome).flatMap Part.localOps =
      wrapper initial l offset outcome := by
  cases outcome with
  | identified id xs target =>
    cases target <;> simp only [parts,headParts,fieldParts,idParts,dispatchParts,wrapper,inspectedTrace,
      tailTrace,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.localOps,
      List.nil_append,List.append_nil,List.append_assoc]
  | _ => simp only [parts,headParts,fieldParts,idParts,wrapper,inspectedTrace,tailTrace,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.localOps,List.nil_append,
      List.append_nil,List.append_assoc]

end Discv5.HandleMessage.X86_64
