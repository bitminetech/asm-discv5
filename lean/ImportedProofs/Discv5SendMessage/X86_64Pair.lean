import ImportedProofs.Discv5SendMessage.X86_64Compare

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : Cpu}
    {e e' : Event}

set_option maxHeartbeats 110000
attribute [local irreducible] PacketEncode.X86_64.History.observe PacketEncode.X86_64.checkTrace
  PacketEncode.X86_64.Execution material selected Layout.encoder

theorem paired_encoding {b : Binding} {frame : PacketEncode.Frame}
    {l₁ l₂ : PacketEncode.Layout} {i₁ i₂ : PacketEncode.Input}
    {s₁ s₂ t₁ t₂ : Cpu} {text : Address → Prop} {env₁ env₂ tick₁ tick₂} {tr₁ tr₂ : PacketEncode.X86_64.History}
    (layout : l₁ = l₂)
    (left : PacketEncode.X86_64.Entry b.encoder b.calls b.copy b.auth l₁ frame i₁ text s₁)
    (right : PacketEncode.X86_64.Entry b.encoder b.calls b.copy b.auth l₂ frame i₂ text s₂)
    (place : s₁.rip = s₂.rip)
    (flag : i₁.flag = i₂.flag) (size : i₁.message.size = i₂.message.size)
    (path : PacketEncode.X86_64.Execution b.encoder b.calls b.copy b.auth l₁ frame i₁ text env₁ tick₁ s₁ tr₁ t₁)
    (path' : PacketEncode.X86_64.Execution b.encoder b.calls b.copy b.auth l₂ frame i₂ text env₂ tick₂ s₂ tr₂ t₂) :
    tr₁.observe frame (PacketEncode.X86_64.checkTrace l₁ s₁ i₁) =
      tr₂.observe frame (PacketEncode.X86_64.checkTrace l₂ s₂ i₂) := by
  subst l₂
  exact X86_64.discv5_packet_encode.equal.publicTrace.2.2
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right place flag size tr₁ tr₂ t₁ t₂ path path'

end Discv5.SendMessage.X86_64
