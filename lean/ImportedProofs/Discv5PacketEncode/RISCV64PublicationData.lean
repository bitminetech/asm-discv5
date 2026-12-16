import ImportedProofs.Discv5PacketEncode.RISCV64Contract
import ImportedProofs.Discv5PacketEncode.RISCV64DecisionData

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


def dispatchData : List Touch := []

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat}

theorem MaskExecution.operands {events} {out : Machine}
    (_run : MaskExecution linked p base stop l f i a text peer tick s events out) :
    let t := ctrArgs s base l.dest l.head f.workingSP
    localData (ctrTrace linked s base l.dest l.head f.workingSP ++ [(t, siteAt linked Transfer.ctr.site)]) = dispatchData := by
  cases linked <;> rfl

theorem SealExecution.operands {events} {out : Machine}
    (_run : SealExecution linked p base stop l f i a text peer tick s events out) :
    let t := gcmArgs s base l.key l.head l.message.base f.workingSP
    localData (gcmTrace linked s base l.key l.head l.message.base ++ [(t, siteAt linked Transfer.gcm.site)]) = dispatchData := by
  cases linked <;> rfl

def PublicationTrace.operands (tr : PublicationTrace) : List Touch :=
  dispatchData ++ localData tr.iv.localOps ++ localData tr.header.localOps ++ localData tr.branch ++
    match tr.body with
    | none => []
    | some (_,block) => dispatchData ++ localData block.localOps

def publicationData (l : Layout) (f : Discv5.PacketEncode.Frame) (flag : UInt64) :=
  dispatchData ++ supplyData l f .iv ++ supplyData l f .masked ++ decisionData f flag ++
    if flag = 1 then [] else dispatchData ++ supplyData l f .sealedBody

theorem PublicationRun.operands {tr} {t : Machine}
    (run : PublicationRun linked p base stop l f i a text peer tick s tr t) :
    PublicationTrace.operands tr = publicationData l f i.flag := by
  obtain ⟨_,_,_,_,_,iv,h,branch,rest⟩ := run
  rw [PublicationTrace.operands,publicationData,iv.data,h.data,branch.data]
  rcases rest with ⟨who,empty,_⟩ | ⟨non,_,_,_,someBody,_,last⟩
  · rw [if_pos who,empty]
  · rw [if_neg non,someBody]
    dsimp only
    rw [last.data]

theorem publication_safe (w : Workspace l f i text) (arch : f.isa = .riscv64) (sizes : Buffers l i a) :
    Touch.Covered l f text (publicationData l f i.flag) := by
  have jump : Touch.Covered l f text (dispatchData) := by
    exact .nil
  unfold publicationData
  refine .append (((jump.append (supply_safe w arch sizes .iv)).append
    (supply_safe w arch sizes .masked)).append (decision_safe w arch i.flag)) ?_
  split
  · exact .nil
  · exact jump.append (supply_safe w arch sizes .sealedBody)

end Discv5.PacketEncode.RISCV64
