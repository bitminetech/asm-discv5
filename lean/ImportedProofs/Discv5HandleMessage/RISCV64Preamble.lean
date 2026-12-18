import ImportedProofs.Discv5HandleMessage.RISCV64Block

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
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def Reaches (c : Driver p base l code d b initial) (ops : List (Part Access)) (s : Machine) :=
  ∃ es, Chain (Step c) ops initial es s

def certified (c : Driver p base l code d b initial) (ops : List (Part Access)) (s : Machine) :=
  ∃ es, Block c ops initial es s

theorem certified.reaches {ops} (h : certified c ops s) : Reaches c ops s := by
  obtain ⟨_,run⟩ := h
  exact ⟨_,run.fixed.run⟩

theorem certified.extend {ops more es} (h : certified c ops s) (k : Block c more s es t) :
    certified c (ops ++ more) t := by
  obtain ⟨_,path⟩ := h
  exact ⟨_,path.append k⟩

def copiedParts (base : Address) (initial : Machine) (l : Layout) (offset : Nat) (body : ByteArray) : List (Part Access) :=
  [.native (prologue base initial),.native (toBody base l offset),
    .copy true ((encodedArea l).base+24) (inputStart l offset+1) body.size]

def lookupParts (base : Address) (l : Layout) (body : ByteArray) (outcome : Decision) :
    List (Part Access) :=
  [.native (lookupTrace base),.field (rootFields body),.native (afterField base l outcome)]

def identifierParts (base : Address) (l : Layout) (body : ByteArray) (outcome : Decision) : List (Part Access) :=
  [.native (toIdentifier base l),.copy false (l.scratch.base+64) (idSource l body) ((outcome.requestId.map ByteArray.size).getD 0)]

structure EnvelopeHost (c : Driver p base l code d b initial) (offset : Nat) (tag : UInt8) (body : ByteArray) : Prop where
  payload : PayloadHost p base l code initial (pushState p initial base 13) body offset tag
  parser : ∀ s, Reaches c (copiedParts base initial l offset body) s →
    ∀ size : RLPDecode.Site.admits .message body, ParserHost p base l code initial s c.pl c.access body size c.layout c.ram (c.cpu (decodeCall base c.pl (enterState p base l s))) c.peers

theorem copy_prefix (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (env : EnvelopeHost c offset tag body) :
    ∃ t, certified c (copiedParts base initial l offset body) t ∧
      PacketEncode.SameBytes (copied l (ramView p (pushState p initial base 13)) body) (ramView p t) l.scratch ∧
      Station p base l code initial t ∧ t.regs.get? .PC = some (sitePC base 37) ∧ Tagged l tag t ∧ t.regs.get? .x19 = some ((encodedArea l).base) := by
  obtain ⟨path,pc,work,plain,frame⟩ := o.begin_run
  obtain ⟨t,ys,setup,transfer,data,post,atReturn,label,ptr⟩ :=
    frame.payload o size pc work plain split env.payload
  have ranges := body_ranges o.valid plain split size.1
  have first := Block.native (c := c) path
  have second := Block.native (c := c) setup
  have issue := payload_issued (s := pushState p initial base 13) (body := body) (tag := tag) (offset := offset)
    post atReturn transfer.2.2.2.1 size.2
  have third := Block.copy (c := c) issue ranges size.2 transfer
  exact ⟨t,⟨_,first.append (second.append third)⟩,data,post,atReturn,label,ptr⟩

end Discv5.HandleMessage.RISCV64
