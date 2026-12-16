import ImportedProofs.Discv5PacketEncode.RISCV64SupplyFetch
import ImportedProofs.Discv5PacketEncode.RISCV64RejectFetch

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


/-- The two crypto setup paths have separate fetch projections in
    MaskExecution and SealExecution. Here we compare all remaining
    instructions, keeping the public call boundaries. -/
def PublicationTrace.SameFetches (x y : PublicationTrace) : Prop :=
  fetches x.iv.localOps = fetches y.iv.localOps ∧
  fetches x.header.localOps = fetches y.header.localOps ∧
  fetches x.branch = fetches y.branch ∧
  x.body.map (fun pair => fetches pair.2.localOps) =
    y.body.map (fun pair => fetches pair.2.localOps)

def History.SameFetches : History → History → Prop
  | .failed xs,.failed ys => fetches xs = fetches ys
  | .written x,.written y =>
      x.clear.map (fun b => fetches b.localOps) = y.clear.map (fun b => fetches b.localOps) ∧
      fetches x.plain.localOps = fetches y.plain.localOps ∧ x.wire.SameFetches y.wire ∧
      fetches x.exit = fetches y.exit
  | _,_ => False

variable {peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick tick' : Nat}
    {t u v : Machine} {i' : Input} {a' : Authdata}

theorem PublicationRun.fetches_eq {tr tr' : PublicationTrace}
    (flag : i.flag = i'.flag)
    (left : PublicationRun linked p base stop l f i a text peer tick s tr t)
    (right : PublicationRun linked p base stop l f i' a' text peer' tick' u tr' v) :
    tr.SameFetches tr' := by
  obtain ⟨_,_,_,_,_,iv,h,branch,rest⟩ := left
  obtain ⟨_,_,_,_,_,iv',h',branch',rest'⟩ := right
  refine ⟨iv.fetches_eq iv',h.fetches_eq h',branch.fetches_eq flag branch',?_⟩
  rcases rest with ⟨who,empty,_⟩ | ⟨non,_,_,_,body,_,last⟩ <;>
    rcases rest' with ⟨who',empty',_⟩ | ⟨non',_,_,_,body',_,last'⟩
  · rw [empty,empty']
  · exact False.elim (non' (flag.symm.trans who))
  · exact False.elim (non (flag.trans who'))
  · rw [body,body']
    exact congrArg some (last.fetches_eq last')

theorem Execution.fetches_eq {tr tr' : History}
    (place : link s = link u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution linked p base l f i text peer tick s tr t)
    (right : Execution linked p base l f i' text peer' tick' u tr' v) :
    fetches (checkTrace linked p base l s i) = fetches (checkTrace linked p base l u i') ∧
      tr.SameFetches tr' := by
  refine ⟨check_fetches flag message,?_⟩
  have choice : l.statusChoice i = l.statusChoice i' := by
    rw [Layout.statusChoice,Layout.statusChoice,flag,message]
  cases tr <;> cases tr'
  · obtain ⟨_,shape,_⟩ := left
    obtain ⟨_,shape',_⟩ := right
    rw [History.SameFetches,shape,shape']
    exact rejection_fetches choice
  · obtain ⟨bad,_⟩ := left
    obtain ⟨_,_,ok,_⟩ := right
    rw [choice,ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨_,_,ok,_⟩ := left
    obtain ⟨bad,_⟩ := right
    rw [← choice,ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨_,_,_,_,_,_,_,header,plain,wire,exit⟩ := left
    obtain ⟨_,_,_,_,_,_,_,header',plain',wire',exit'⟩ := right
    rw [← place] at header' plain' wire'
    rw [← flag] at header'
    exact ⟨header_fetches header header',plain.fetches_eq plain',
      wire.fetches_eq flag wire',exit.fetches_eq exit'⟩

end Discv5.PacketEncode.RISCV64
