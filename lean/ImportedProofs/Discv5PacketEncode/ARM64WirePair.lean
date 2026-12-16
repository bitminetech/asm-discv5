import ImportedProofs.Discv5PacketEncode.ARM64WireCost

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


def PublicationTrace.Paired (tr tr' : PublicationTrace) : Prop :=
  tr.mask = tr'.mask ∧ tr.iv.children = tr'.iv.children ∧
  tr.header.children = tr'.header.children ∧ tr.branch.length = tr'.branch.length ∧
  tr.body.map (fun b => (b.1,b.2.children)) =
    tr'.body.map (fun b => (b.1,b.2.children))

variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : State} {i' : Input} {a' : Authdata}

theorem PublicationRun.paired {tr tr' : PublicationTrace}
    (copy : Equal Copy.ARM64.requirements) (store : Equal StoreBE.ARM64.requirements)
    (sizes : Buffers l i a) (other : Buffers l i' a')
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (header : (clear i a).size = (clear i' a').size)
    (wire : (resultBytes i a).size = (resultBytes i' a').size)
    (first : PublicationRun base p calls l f i a text peer tick s tr t)
    (second : PublicationRun base p calls l f i' a' text peer' tick' u tr' v) :
    tr.steps = tr'.steps ∧ tr.Paired tr' := by
  obtain ⟨_,_,_,_,mask,iv,h,branch,rest⟩ := first
  obtain ⟨_,_,_,_,mask',iv',h',branch',rest'⟩ := second
  obtain ⟨_,_,_,_,_,m,_⟩ := mask
  obtain ⟨_,_,_,_,_,m',_⟩ := mask'
  have ctr := m.public_events m' sizes other header
  obtain ⟨ivSteps,ivEvents⟩ := iv.paired copy store sizes other header wire iv'
  obtain ⟨hSteps,hEvents⟩ := h.paired copy store sizes other header wire h'
  have branches : tr.branch.length = tr'.branch.length := by
    rw [branch.steps,branch'.steps,flag]
  rw [PublicationTrace.steps,PublicationTrace.steps,ctr,ivSteps,hSteps,branches]
  unfold PublicationTrace.Paired
  rcases rest with ⟨who,empty,_⟩ | ⟨non,events,block,_,body,authRun,last⟩ <;>
    rcases rest' with ⟨who',empty',_⟩ | ⟨non',events',block',_,body',authRun',last'⟩
  · rw [empty,empty']
    exact ⟨rfl,ctr,ivEvents,hEvents,branches,rfl⟩
  · exact False.elim (non' (flag.symm.trans who))
  · exact False.elim (non (flag.trans who'))
  · obtain ⟨_,_,_,_,_,gcm,_⟩ := authRun
    obtain ⟨_,_,_,_,_,gcm',_⟩ := authRun'
    have authEvents := gcm.public_events gcm' message header
    obtain ⟨copySteps,copyEvents⟩ := last.paired copy store sizes other header wire last'
    rw [body,body']
    dsimp only [Option.map]
    rw [authEvents,copySteps,copyEvents]
    exact ⟨rfl,ctr,ivEvents,hEvents,branches,rfl⟩

end Discv5.PacketEncode.ARM64
