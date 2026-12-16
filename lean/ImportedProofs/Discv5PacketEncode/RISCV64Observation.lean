import ImportedProofs.Discv5PacketEncode.RISCV64Pair
import ImportedProofs.Discv5PacketEncode.RISCV64ParentFetch
import ImportedProofs.Discv5PacketEncode.RISCV64ParentData

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


abbrev Fetched := List Discv5.LogDistance.RISCV64.Site
abbrev ChildEvents := List Copy.RISCV64.Access × List StoreBE.RISCV64.Access

/-- The projection contains only public observations, with the
    positions of the copy, integer and cipher calls preserved. -/
structure BodyView where
  clearOps : List Fetched
  clearCalls : List ChildEvents
  plainOps : Fetched
  plainCall : ChildEvents
  mask : List (List Crypto.RISCV64.Access)
  ivOps : Fetched
  ivCall : ChildEvents
  headerOps : Fetched
  headerCall : ChildEvents
  branch : Fetched
  sealAndCopy : Option (List (List Crypto.RISCV64.Access) × ChildEvents)
  sealedOps : Option Fetched

structure Observation where
  checks : Fetched
  body : Option BodyView
  finish : Fetched
  operands : List Touch
  instructions : Nat

def History.bodyView : History → Option BodyView
  | .failed _ => none
  | .written t => some
    ⟨t.clear.map (fun b => fetches b.localOps),t.clear.map BlockTrace.children,
     fetches t.plain.localOps,t.plain.children,t.wire.mask,
     fetches t.wire.iv.localOps,t.wire.iv.children,
     fetches t.wire.header.localOps,t.wire.header.children,fetches t.wire.branch,
     t.wire.body.map (fun b => (b.1,b.2.children)),
     t.wire.body.map (fun b => fetches b.2.localOps)⟩

def History.finishView : History → Fetched
  | .failed ops => fetches ops
  | .written t => fetches t.exit

def History.observe (initial : LocalTrace) (tr : History) : Observation :=
  ⟨fetches initial,tr.bodyView,tr.finishView,tr.operands initial,tr.steps initial.length⟩

private theorem views {tr tr' : History} (same : tr.Paired tr') (code : tr.SameFetches tr') :
    tr.bodyView = tr'.bodyView ∧ tr.finishView = tr'.finishView := by
  cases tr <;> cases tr'
  · exact ⟨rfl,code⟩
  · exact False.elim same
  · exact False.elim same
  · obtain ⟨cs,pl,⟨mask,iv,head,_,body⟩,_⟩ := same
    obtain ⟨cs',pl',⟨iv',head',branch,body'⟩,exit⟩ := code
    refine ⟨?_,exit⟩
    rw [History.bodyView,History.bodyView,cs,pl,mask,iv,head,body,cs',pl',iv',head',branch,body']

variable {peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick tick' : Nat}
    {t u v : Machine} {i' : Input}

theorem Execution.observe_eq {tr tr' : History}
    (copy : Equal Copy.RISCV64.requirements) (store : Equal StoreBE.RISCV64.requirements)
    (entry : Entry linked p base l f i text s) (entry' : Entry linked p base l f i' text u)
    (place : link s = link u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution linked p base l f i text peer tick s tr t)
    (right : Execution linked p base l f i' text peer' tick' u tr' v) :
    tr.observe (checkTrace linked p base l s i) = tr'.observe (checkTrace linked p base l u i') := by
  obtain ⟨same,steps⟩ := left.paired copy store entry entry' place flag message right
  obtain ⟨first,code⟩ := left.fetches_eq place flag message right
  obtain ⟨body,ret⟩ := views same code
  have data := left.parent_paired entry entry' flag message right
  rw [History.observe,History.observe,first,body,ret,steps,data]

end Discv5.PacketEncode.RISCV64
