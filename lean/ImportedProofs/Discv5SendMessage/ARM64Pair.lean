import ImportedProofs.Discv5SendMessage.ARM64Compare

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : State}
    {e e' : Event}

set_option maxHeartbeats 110000
attribute [local irreducible] PacketEncode.ARM64.History.observe PacketEncode.ARM64.checkTrace
  PacketEncode.ARM64.Execution material selected Layout.encoder

theorem paired_encoding {b : Binding} {frame : PacketEncode.Frame}
    {l₁ l₂ : PacketEncode.Layout} {i₁ i₂ : PacketEncode.Input}
    {s₁ s₂ t₁ t₂ : State} {text : Address → Prop} {env₁ env₂ tick₁ tick₂} {tr₁ tr₂ : PacketEncode.ARM64.History}
    (layout : l₁ = l₂)
    (left : PacketEncode.ARM64.Entry b.encoder b.calls l₁ frame i₁ text s₁)
    (right : PacketEncode.ARM64.Entry b.encoder b.calls l₂ frame i₂ text s₂)
    (place : s₁.pc = s₂.pc)
    (flag : i₁.flag = i₂.flag) (size : i₁.message.size = i₂.message.size)
    (path : PacketEncode.ARM64.Execution b.encoder b.calls l₁ frame i₁ text env₁ tick₁ s₁ tr₁ t₁)
    (path' : PacketEncode.ARM64.Execution b.encoder b.calls l₂ frame i₂ text env₂ tick₂ s₂ tr₂ t₂) :
    tr₁.observe (PacketEncode.ARM64.checkTrace b.encoder l₁ s₁ i₁) =
      tr₂.observe (PacketEncode.ARM64.checkTrace b.encoder l₂ s₂ i₂) := by
  subst l₂
  exact ARM64.discv5_packet_encode.equal.publicTrace.2.2
    _ _ _ _ _ _ _ _ _ _ _ _ _ left right place flag size tr₁ tr₂ t₁ t₂ path path'

end Discv5.SendMessage.ARM64
