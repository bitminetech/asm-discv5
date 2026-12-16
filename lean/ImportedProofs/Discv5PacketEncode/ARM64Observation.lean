import ImportedProofs.Discv5PacketEncode.ARM64Pair
import ImportedProofs.Discv5PacketEncode.ARM64ParentFetch
import ImportedProofs.Discv5PacketEncode.ARM64ParentData

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


abbrev Fetched := List (Address × Instr)
abbrev ChildEvents := List Copy.ARM64.Observation × List StoreBE.ARM64.Observation

/-- The projection contains only public observations, with the
    positions of the copy, integer and cipher calls preserved. -/
structure BodyView where
  clearOps : List Fetched
  clearCalls : List ChildEvents
  plainOps : Fetched
  plainCall : ChildEvents
  mask : List Crypto.AES128CTR.ARM64.wrapperSpecification.Event
  ivOps : Fetched
  ivCall : ChildEvents
  headerOps : Fetched
  headerCall : ChildEvents
  branch : Fetched
  sealAndCopy : Option (List Crypto.AES128GCMAE.ARM64.specification.Event × ChildEvents)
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

variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : State} {i' : Input}

theorem Execution.observe_eq {tr tr' : History}
    (copy : Equal Copy.ARM64.requirements) (store : Equal StoreBE.ARM64.requirements)
    (entry : Entry p calls l f i text s) (entry' : Entry p calls l f i' text u)
    (place : s.pc = u.pc)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution p calls l f i text peer tick s tr t)
    (right : Execution p calls l f i' text peer' tick' u tr' v) :
    tr.observe (checkTrace p l s i) = tr'.observe (checkTrace p l u i') := by
  obtain ⟨same,steps⟩ := left.paired copy store entry entry' place flag message right
  obtain ⟨first,code⟩ := left.fetches_eq entry entry' place flag message right
  obtain ⟨body,ret⟩ := views same code
  have data := left.parent_paired entry entry' flag message right
  rw [History.observe,History.observe,first,body,ret,steps,data]

end Discv5.PacketEncode.ARM64
