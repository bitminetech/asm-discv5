import ImportedProofs.Discv5PacketEncode.RISCV64Budget
import ImportedProofs.Discv5PacketEncode.RISCV64WirePair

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


theorem rejection_length : (rejectionOps linked base s (checkedState linked p base l s i) (l.statusChoice i)).length =
    if l.statusChoice i = .invalid then 18 else 17 := by
  unfold rejectionOps
  split <;> rfl

def History.Paired : History → History → Prop
  | .failed ops, .failed ops' => ops.length = ops'.length
  | .written tr, .written tr' =>
      tr.clear.map BlockTrace.children = tr'.clear.map BlockTrace.children ∧
      tr.plain.children = tr'.plain.children ∧ tr.wire.Paired tr'.wire ∧
      tr.exit.length = tr'.exit.length
  | _,_ => False

variable {peer peer' : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick tick' : Nat}
    {t u v : Machine} {i' : Input}

/-- Only lengths, placement and the flag are shared across the two
    invocations. In particular the IV, key and message
    contents, scratch and peer actions can differ. -/
theorem Execution.paired {tr tr' : History}
    (copy : Equal Copy.RISCV64.requirements) (store : Equal StoreBE.RISCV64.requirements)
    (entry : Entry linked p base l f i text s) (entry' : Entry linked p base l f i' text u)
    (place : link s = link u)
    (flag : i.flag = i'.flag) (message : i.message.size = i'.message.size)
    (left : Execution linked p base l f i text peer tick s tr t)
    (right : Execution linked p base l f i' text peer' tick' u tr' v) :
    tr.Paired tr' ∧ tr.steps (checkTrace linked p base l s i).length =
      tr'.steps (checkTrace linked p base l u i').length := by
  have choice : l.statusChoice i = l.statusChoice i' := by
    rw [Layout.statusChoice,Layout.statusChoice,flag,message]
  rw [check_steps,check_steps,flag,message]
  cases tr <;> cases tr'
  · obtain ⟨bad,shape,_⟩ := left
    obtain ⟨_,shape',_⟩ := right
    rw [History.Paired,History.steps,History.steps,shape,shape',
      rejection_length,rejection_length,choice]
    exact ⟨rfl,rfl⟩
  · obtain ⟨bad,_,_⟩ := left
    obtain ⟨_,_,ok,_⟩ := right
    rw [choice,ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨_,_,ok,_⟩ := left
    obtain ⟨bad,_⟩ := right
    rw [← choice,ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨a,ok,selected,_,_,_,_,header,plain,wire,exit⟩ := left
    obtain ⟨a',ok',selected',_,_,_,_,header',plain',wire',exit'⟩ := right
    have sizes := buffer_sizes entry.w.valid ok
    have other := buffer_sizes entry'.w.valid ok'
    rw [selected,selected'] at choice
    obtain ⟨h,w⟩ := Choice.write.inj choice
    rw [← place] at header' plain' wire'
    rw [← flag] at header'
    have clearEvents := header_children copy store header header'
    obtain ⟨plainSteps,plainEvents⟩ := plain.paired copy store sizes other h w plain'
    obtain ⟨wireSteps,wireEvents⟩ := wire.paired copy store sizes other flag message h w wire'
    exact ⟨⟨clearEvents,plainEvents,wireEvents,exit.steps.trans exit'.steps.symm⟩,
      by rw [History.steps,History.steps,header_steps header,
        header_steps header',plainSteps,wireSteps,exit.steps,exit'.steps]⟩

end Discv5.PacketEncode.RISCV64
