import ImportedProofs.Discv5HandleMessage.X86_64CloseStep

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
variable {h : Handler} {b : Directory} {spChild : Address} {r : OnAddNode.Reader}
  {id : ByteArray} {xs : List Item}

structure Departure (code : Word → Prop) (initial t : Cpu) (h : Handler) : Prop where
  target : t.rip = childPC initial.rip (callee h)
  back : continuation t = sitePC initial.rip (resume h)
  saved : Shield code (byteView (frameState initial).mem) (byteView t.mem)
  stack : t.regs.rsp = (stack initial).base - 8#64
  fixed : fixedRegs t = fixedRegs initial
  live : t.ms = none
  direction : t.flags.df = false

structure Offered (l : Layout) (code : Word → Prop) (initial t : Cpu)
    (h : Handler) (spChild : Word) (d : SendMessage.Input) (b : Directory)
    (body id : ByteArray) (xs : List Item) : Prop where
  departure : Departure code initial t h
  work : t.regs.rdi = l.scratch.base
  held : Retained (childLayout l spChild) (byteView initial.mem) (byteView t.mem)
  stored : Stored (childLayout l spChild) (byteView t.mem) body id xs
  supplied : Supplied (childLayout l spChild) (byteView initial.mem) (byteView t.mem) d b id xs h

theorem offer (here : Station l code initial s) (o : Origin auth l code d initial plaintext offset)
    (pc : Cursor initial 51 s) (held : Tagged l tag s)
    (selected : handler tag = some h) (data : Stored l (byteView s.mem) body id xs)
    (v : (childLayout l spChild).Valid d) (reply : l.origin = .reply)
    (source : Needs (childLayout l spChild) (byteView initial.mem) d b id xs h)
    (valid : ∀ j, canonical (sitePC initial.rip j) = true)
    (dest : canonical (childPC initial.rip (callee h)) = true) :
    let t := invokeState initial.rip h (routeState initial.rip tag.toBitVec s (some h))
    Replay initial.rip (continuation initial) s (toHandler initial (some h)) t ∧
    Offered l code initial t h spChild d b body id xs := by
  let t := invokeState initial.rip h (routeState initial.rip tag.toBitVec s (some h))
  obtain ⟨_,_,sep,outside,_⟩ := here.slot o
  obtain ⟨trace,path,_,schedule,arg,loc,back,stackEq,regs,live,keep,stored,supplied⟩ :=
    handoff o.entry pc held valid selected data here.data v reply source o.valid dest sep outside
  have safe : Shield code (byteView s.mem) (byteView t.mem) :=
    invoke_shield initial.rip tag.toBitVec h (here.link o)
  rw [here.stack] at schedule stackEq
  have fixed : fixedRegs t = fixedRegs initial := regs.trans here.fixed
  have direction : t.flags.df = false := by
    have df := fixed
    simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at df
    exact df.2.2.2.2.2.trans o.direction
  rw [schedule] at path
  exact ⟨path,⟨loc,back,here.saved.trans safe,stackEq,fixed,live,direction⟩,
    arg,keep.child spChild,stored,supplied⟩

theorem Offered.entry (prepared : Offered l code initial t h spChild d b body id xs)
    (arch : l.isa = .x86_64)
    (allocation : FrameAt (frame (childLayout l spChild) h) (stack initial).base)
    (views : OnNodes.Views r (byteView initial.mem))
    (source : Needs (childLayout l spChild) (byteView initial.mem) d b id xs h)
    {c : HandlerDriver (childLayout l spChild) (byteView initial.mem) d b id xs code t h}
    (grants : Mapping auth (childLayout l spChild) (byteView initial.mem) d b id xs code t r h c) :
    (service auth (childLayout l spChild) (byteView initial.mem) d b id xs code t h c).entry :=
  handler_entry arch allocation grants prepared.departure.live prepared.departure.stack prepared.departure.direction
    prepared.work prepared.supplied prepared.stored views source prepared.held

end Discv5.HandleMessage.X86_64
