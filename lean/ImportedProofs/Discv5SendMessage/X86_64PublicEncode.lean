import ImportedProofs.Discv5SendMessage.X86_64Pair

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

private theorem packet_shape (i k : Input) (x y : Material) (size : x.message.size = y.message.size) :
    (packet i x).flag = (packet k y).flag ∧ (packet i x).message.size = (packet k y).message.size :=
  ⟨rfl,size⟩

set_option maxHeartbeats 160000
theorem encode_trace (same : Comparable c f initial other)
    (left : Observed c initial .encode e) (right : Observed f other .encode e') : e = e' := by
  cases left with
  | encode target step =>
    cases right with
    | encode target' step' =>
      cases step with
      | encode entry run =>
        cases step' with
        | encode entry' run' =>
          rw [← same.start] at target'
          have loc := target.trans target'.symm
          have layout : l.encoder (selected i) 0 = l.encoder (selected k) 0 := by rw [same.choices.found]
          rewrite [← same.links] at entry' run'
          have shape := packet_shape i k (material i) (material k) same.choices.size
          have paired := paired_encoding (b := c.bind) layout
            entry entry' loc shape.1 shape.2 run run'
          exact congrArg Event.encode paired

end Discv5.SendMessage.X86_64
