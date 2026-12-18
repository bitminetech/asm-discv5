import ImportedProofs.Discv5HandleMessage.RISCV64CloseStep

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
variable {h : Handler} {b : Directory} {spChild : Address} {r : OnAddNode.Reader}
  {id : ByteArray} {xs : List Item}

structure Departure (p : Placement) (base : Address) (code : Word → Prop) (initial t : Machine) (h : Handler) : Prop where
  target : t.regs.get? .PC = some (childPC base (callee h))
  back : link t = sitePC base (resume h)
  resident : Resident t
  saved : Shield code (ramView p (pushState p initial base 13)) (ramView p t)
  stack : t.regs.get? .x2 = some (stack initial).base
  fixed : fixedRegs t = fixedRegs initial

structure Offered (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (initial t : Machine)
    (h : Handler) (spChild : Word) (d : SendMessage.Input) (b : Directory)
    (body id : ByteArray) (xs : List Item) : Prop where
  departure : Departure p base code initial t h
  work : t.regs.get? .x10 = some l.scratch.base
  held : Retained (childLayout l spChild) (ramView p initial) (ramView p t)
  stored : Stored (childLayout l spChild) (ramView p t) body id xs
  supplied : Supplied (childLayout l spChild) (ramView p initial) (ramView p t) d b id xs h

theorem offer (here : Station p base l code initial s)
    (region : RegionReady p s base (link initial)) (pc : s.regs.get? .PC = some (sitePC base 75)) (held : Tagged l tag s)
    (selected : handler tag = some h) (data : Stored l (ramView p s) body id xs)
    (v : (childLayout l spChild).Valid d) (reply : l.origin = .reply)
    (source : Needs (childLayout l spChild) (ramView p initial) d b id xs h)
    (aligned : Sail.BitVec.access (childPC base (callee h)) 0 = 0#1) :
    let t := invokeState base h (routeState base l.scratch.base tag.toBitVec s (some h))
    BodyReplay base (link initial) s (toHandler base (some h)) t ∧
    Offered p base l code initial t h spChild d b body id xs := by
  let t := invokeState base h (routeState base l.scratch.base tag.toBitVec s (some h))
  obtain ⟨trace,path,_,schedule,arg,loc,back,stackEq,regs,keep,stored,supplied⟩ :=
    handoff region pc held selected data here.data v reply source aligned
  have safe : Shield code (ramView p s) (ramView p t) :=
    invoke_shield base l.scratch.base tag.toBitVec h
  have target : link t = sitePC base (resume h) := by
    change t.regs.get? .x1 = _ at back
    unfold link
    rw [back]
    rfl
  rw [schedule] at path
  have regsAtCall : Resident t := by
    unfold t
    cases h <;> simp only [invokeState,routeState,skipPingState,skipPongState,skipFindNodeState,skipNodesState,
        skipTalkReqState,handlerArgsState] <;>
      (with_reducible (repeat first | apply Resident.advance | apply Resident.branch | apply Resident.call)) <;>
      exact here.resident
  exact ⟨path,⟨loc,target,regsAtCall,here.saved.trans safe,stackEq.trans here.stack,regs.trans here.fixed⟩,
    arg,keep.child spChild,stored,supplied⟩

theorem Offered.entry (prepared : Offered p base l code initial t h spChild d b body id xs)
    (arch : l.isa = .riscv64)
    (allocation : FrameAt (frame (childLayout l spChild) h) (stack initial).base)
    (views : OnNodes.Views r (ramView p initial))
    (source : Needs (childLayout l spChild) (ramView p initial) d b id xs h)
    {c : HandlerDriver p (childPC base (callee h)) (childLayout l spChild) (ramView p initial) d b id xs code t h}
    (grants : Mapping p (childPC base (callee h)) (childLayout l spChild) (ramView p initial) d b id xs code t r h c) :
    (service p (childPC base (callee h)) (childLayout l spChild) (ramView p initial) d b id xs code t h c).entry :=
  handler_entry arch allocation grants prepared.departure.target prepared.departure.stack prepared.departure.resident
    prepared.work prepared.supplied prepared.stored views source prepared.held

end Discv5.HandleMessage.RISCV64
