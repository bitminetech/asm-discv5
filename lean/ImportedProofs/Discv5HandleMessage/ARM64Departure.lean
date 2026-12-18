import ImportedProofs.Discv5HandleMessage.ARM64CloseStep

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
variable {h : Handler} {b : Directory} {spChild : Address} {r : OnAddNode.Reader}
  {id : ByteArray} {xs : List Item}

structure Departure (code : Word → Prop) (initial t : State) (h : Handler) : Prop where
  target : t.pc = childPC initial.pc (callee h)
  back : continuation t = sitePC initial.pc (resume h)
  saved : Shield code (pushed initial 6).mem t.mem
  stack : t.sp = (stack initial).base
  fixed : fixedRegs t = fixedRegs initial
  live : t.status = .Running

structure Offered (l : Layout) (code : Word → Prop) (initial t : State)
    (h : Handler) (spChild : Word) (d : SendMessage.Input) (b : Directory)
    (body id : ByteArray) (xs : List Item) : Prop where
  departure : Departure code initial t h
  work : t.readReg64 (.gpr 0) = l.scratch.base
  held : Retained (childLayout l spChild) initial.mem t.mem
  stored : Stored (childLayout l spChild) t.mem body id xs
  supplied : Supplied (childLayout l spChild) initial.mem t.mem d b id xs h

theorem offer (here : Station l code initial s) (o : Origin l code d initial plaintext offset)
    (pc : Cursor initial 62 s) (held : Tagged l tag s)
    (selected : handler tag = some h) (data : Stored l s.mem body id xs)
    (v : (childLayout l spChild).Valid d) (reply : l.origin = .reply)
    (source : Needs (childLayout l spChild) initial.mem d b id xs h) :
    let t := invokeState initial.pc h (routeState initial.pc tag.toBitVec s (some h))
    Replay initial.pc (continuation initial) s (toHandler initial (some h)) t ∧
    Offered l code initial t h spChild d b body id xs := by
  let t := invokeState initial.pc h (routeState initial.pc tag.toBitVec s (some h))
  obtain ⟨trace,path,_,schedule,arg,loc,back,stackEq,regs,live,keep,stored,supplied⟩ :=
    handoff o.entry pc held selected data here.data v reply source
  have safe : Shield code s.mem t.mem :=
    invoke_shield initial.pc tag.toBitVec h
  rw [schedule] at path
  exact ⟨path,⟨loc,back,here.saved.trans safe,stackEq.trans here.stack,regs.trans here.fixed,live⟩,
    arg,keep.child spChild,stored,supplied⟩

theorem Offered.entry (prepared : Offered l code initial t h spChild d b body id xs)
    (arch : l.isa = .arm64)
    (allocation : FrameAt (frame (childLayout l spChild) h) (stack initial).base)
    (views : OnNodes.Views r initial.mem)
    (source : Needs (childLayout l spChild) initial.mem d b id xs h)
    {c : HandlerDriver (childLayout l spChild) initial.mem d b id xs code t h}
    (grants : Mapping (childLayout l spChild) initial.mem d b id xs code t r h c) :
    (service (childLayout l spChild) initial.mem d b id xs code t h c).entry :=
  handler_entry arch allocation grants prepared.departure.live prepared.departure.stack
    prepared.work prepared.supplied prepared.stored views source prepared.held

end Discv5.HandleMessage.ARM64
