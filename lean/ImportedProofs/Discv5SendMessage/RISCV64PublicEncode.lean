import ImportedProofs.Discv5SendMessage.RISCV64Pair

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
          rewrite [← same.links,← same.base] at entry' run' ⊢
          have shape := packet_shape i k (material i) (material k) same.choices.size
          have paired := paired_encoding (b := c.bind) (root := c.base) layout
            entry entry' loc shape.1 shape.2 run run'
          exact congrArg Event.encode paired

end Discv5.SendMessage.RISCV64
