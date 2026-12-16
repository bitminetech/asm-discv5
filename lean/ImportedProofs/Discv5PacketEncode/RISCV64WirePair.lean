import ImportedProofs.Discv5PacketEncode.RISCV64WireCost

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


def PublicationTrace.Paired (tr tr' : PublicationTrace) : Prop :=
  tr.mask = tr'.mask ∧ tr.iv.children = tr'.iv.children ∧
  tr.header.children = tr'.header.children ∧ tr.branch.length = tr'.branch.length ∧
  tr.body.map (fun b => (b.1,b.2.children)) =
    tr'.body.map (fun b => (b.1,b.2.children))

variable {peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick tick' : Nat}
    {t u v : Machine} {i' : Input} {a' : Authdata}

theorem PublicationRun.paired {tr tr' : PublicationTrace}
    (copy : Equal Copy.RISCV64.requirements) (store : Equal StoreBE.RISCV64.requirements)
    (sizes : Buffers l i a) (other : Buffers l i' a')
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (header : (clear i a).size = (clear i' a').size)
    (wire : (resultBytes i a).size = (resultBytes i' a').size)
    (first : PublicationRun linked p base stop l f i a text peer tick s tr t)
    (second : PublicationRun linked p base stop l f i' a' text peer' tick' u tr' v) :
    tr.steps = tr'.steps ∧ tr.Paired tr' := by
  obtain ⟨_,_,_,_,mask,iv,h,branch,rest⟩ := first
  obtain ⟨_,_,_,_,mask',iv',h',branch',rest'⟩ := second
  obtain ⟨_,_,_,_,_,m,_⟩ := mask
  obtain ⟨_,_,_,_,_,m',_⟩ := mask'
  have size : (plainHeader i a).size = (plainHeader i' a').size := by
    rw [sizes.clearLen,other.clearLen] at header
    exact Nat.add_left_cancel header
  have ctr := m.public_events m' size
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

end Discv5.PacketEncode.RISCV64
