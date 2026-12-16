import ImportedProofs.Discv5PacketEncode.X86_64Pair
import ImportedProofs.Discv5PacketEncode.X86_64ParentFetch
import ImportedProofs.Discv5PacketEncode.X86_64ParentData

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


abbrev Fetched := List (Address × Instr)
abbrev ChildEvents := List Copy.X86_64.Observation × List StoreBE.X86_64.Observation

/-- The projection contains only public observations, with the
    positions of the copy, integer and cipher calls preserved. -/
structure BodyView where
  clearOps : List Fetched
  clearCalls : List ChildEvents
  plainOps : Fetched
  plainCall : ChildEvents
  mask : List Crypto.AES128CTR.X86_64.wrapperSpecification.Event
  ivOps : Fetched
  ivCall : ChildEvents
  headerOps : Fetched
  headerCall : ChildEvents
  branch : Fetched
  sealAndCopy : Option (List Crypto.AES128GCMAE.X86_64.specification.Event × ChildEvents)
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

def History.observe (f : Discv5.PacketEncode.Frame) (initial : LocalTrace) (tr : History) : Observation :=
  ⟨fetches initial,tr.bodyView,tr.finishView,tr.operands f initial,tr.steps initial.length⟩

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
    {t u v : Cpu} {i' : Input}

theorem Execution.observe_eq {tr tr' : History}
    (copy : Equal Copy.X86_64.requirements) (store : Equal StoreBE.X86_64.requirements)
    (entry : Entry p calls g auth l f i text s) (entry' : Entry p calls g auth l f i' text u)
    (place : s.rip = u.rip)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution p calls g auth l f i text peer tick s tr t)
    (right : Execution p calls g auth l f i' text peer' tick' u tr' v) :
    tr.observe f (checkTrace l s i) = tr'.observe f (checkTrace l u i') := by
  obtain ⟨same,steps⟩ := left.paired copy store entry entry' place flag message right
  obtain ⟨first,code⟩ := left.fetches_eq entry entry' place flag message right
  obtain ⟨body,ret⟩ := views same code
  have data := left.parent_paired entry entry' flag message right
  rw [History.observe,History.observe,first,body,ret,steps,data]

end Discv5.PacketEncode.X86_64
