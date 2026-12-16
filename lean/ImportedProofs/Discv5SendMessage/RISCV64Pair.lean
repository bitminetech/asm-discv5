import ImportedProofs.Discv5SendMessage.RISCV64Compare

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context p l i code} {f : Context p l k code} {initial other : Machine}
    {e e' : Event}

set_option maxHeartbeats 110000
attribute [local irreducible] PacketEncode.RISCV64.History.observe PacketEncode.RISCV64.checkTrace
  PacketEncode.RISCV64.Execution material selected Layout.encoder

theorem paired_encoding {b : Binding} {root : Address} {frame : PacketEncode.Frame}
    {l₁ l₂ : PacketEncode.Layout} {i₁ i₂ : PacketEncode.Input}
    {s₁ s₂ t₁ t₂ : Machine} {text : Address → Prop} {env₁ env₂ tick₁ tick₂} {tr₁ tr₂ : PacketEncode.RISCV64.History}
    (layout : l₁ = l₂)
    (left : PacketEncode.RISCV64.Entry b.encoder p (childPC root .encode) l₁ frame i₁ text s₁)
    (right : PacketEncode.RISCV64.Entry b.encoder p (childPC root .encode) l₂ frame i₂ text s₂)
    (place : link s₁ = link s₂)
    (flag : i₁.flag = i₂.flag) (size : i₁.message.size = i₂.message.size)
    (path : PacketEncode.RISCV64.Execution b.encoder p (childPC root .encode) l₁ frame i₁ text env₁ tick₁ s₁ tr₁ t₁)
    (path' : PacketEncode.RISCV64.Execution b.encoder p (childPC root .encode) l₂ frame i₂ text env₂ tick₂ s₂ tr₂ t₂) :
    tr₁.observe (PacketEncode.RISCV64.checkTrace b.encoder p (childPC root .encode) l₁ s₁ i₁) =
      tr₂.observe (PacketEncode.RISCV64.checkTrace b.encoder p (childPC root .encode) l₂ s₂ i₂) := by
  subst l₂
  exact RISCV64.discv5_packet_encode.equal.publicTrace.2.2
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right place flag size tr₁ tr₂ t₁ t₂ path path'

end Discv5.SendMessage.RISCV64
