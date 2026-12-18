import ImportedProofs.Discv5HandleMessage.ARM64Block

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def Reaches (c : Driver l code d b initial) (ops : List (Part Access)) (s : State) :=
  ∃ es, Chain (Step c) ops initial es s

def certified (c : Driver l code d b initial) (ops : List (Part Access)) (s : State) :=
  ∃ es, Block c ops initial es s

theorem certified.reaches {ops} (h : certified c ops s) : Reaches c ops s := by
  obtain ⟨_,run⟩ := h
  exact ⟨_,run.fixed.run⟩

theorem certified.extend {ops more es} (h : certified c ops s) (k : Block c more s es t) :
    certified c (ops ++ more) t := by
  obtain ⟨_,path⟩ := h
  exact ⟨_,path.append k⟩

def copiedParts (initial : State) (l : Layout) (offset : Nat) (body : ByteArray) : List (Part Access) :=
  [.native (prologue initial),.native (toBody initial l offset),
    .copy true ((encodedArea l).base+24) (inputStart l offset+1) body.size]

def lookupParts (initial : State) (l : Layout) (body : ByteArray) (outcome : Decision) :
    List (Part Access) :=
  [.native (lookupTrace initial.pc),.field (rootFields body),.native (afterField initial l outcome)]

def identifierParts (initial : State) (l : Layout) (body : ByteArray) (outcome : Decision) : List (Part Access) :=
  [.native (toIdentifier initial l),.copy false (l.scratch.base+64) (idSource l body) ((outcome.requestId.map ByteArray.size).getD 0)]

structure EnvelopeHost (c : Driver l code d b initial) (offset : Nat) (tag : UInt8) (body : ByteArray) : Prop where
  payload : PayloadHost l code initial (pushed initial 6) body offset tag
  parser : ∀ s, Reaches c (copiedParts initial l offset body) s →
    ParserHost l code initial s c.pl c.access body

theorem copy_prefix (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (env : EnvelopeHost c offset tag body) :
    ∃ t, certified c (copiedParts initial l offset body) t ∧
      PacketEncode.SameBytes (copied l (pushed initial 6).mem body) t.mem l.scratch ∧
      Station l code initial t ∧ Cursor initial 28 t ∧ Tagged l tag t ∧ t.readReg64 (.gpr 21) = (encodedArea l).base := by
  obtain ⟨path,pc,work,plain,frame⟩ := o.begin_run
  obtain ⟨t,ys,setup,transfer,data,post,atReturn,label,ptr⟩ :=
    frame.payload o size pc work plain split env.payload
  have ranges := body_ranges o.valid plain split size.1
  have first := Block.native (c := c) path
  have second := Block.native (c := c) setup
  have issue := payload_issued (s := pushed initial 6) (body := body) (tag := tag) (offset := offset)
    post atReturn transfer.2.2.2.1 work size.2
  have third := Block.copy (c := c) issue ranges size.2 transfer
  exact ⟨t,⟨_,first.append (second.append third)⟩,data,post,atReturn,label,ptr⟩

end Discv5.HandleMessage.ARM64
