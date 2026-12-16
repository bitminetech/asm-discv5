import ImportedProofs.Discv5SendMessage.X86_64PublicDraw
import ImportedProofs.Discv5SendMessage.X86_64PublicEncode
import ImportedProofs.Discv5SendMessage.X86_64PublicFind
import ImportedProofs.Discv5SendMessage.X86_64PublicSend
import ImportedProofs.Discv5SendMessage.X86_64Wrap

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

theorem paired_event {label} (same : Comparable c f initial other)
    (left : Observed c initial label e) (right : Observed f other label e') : e = e' := by
  cases label with
  | body =>
    cases left with
    | body le =>
      cases right with
      | body re => exact congrArg Event.body (le.symm.trans re)
  | draw => exact draw_trace same left right
  | copy => exact copy_trace same left right
  | find => exact find_trace same left right
  | storeBE => exact prefix_trace same left right
  | encode => exact encode_trace same left right
  | send => exact send_trace same left right

theorem paired_records {ls es fs} (same : Comparable c f initial other)
    (left : Recorded c initial ls es) (right : Recorded f other ls fs) : es = fs := by
  induction left generalizing fs with
  | nil => cases right; rfl
  | cons head _ ih =>
    cases right with
    | cons head' tail => exact congrArg₂ List.cons (paired_event same head head') (ih tail)

theorem public_trace {es fs t u} (h : Invocation c initial) (h' : Invocation f other)
    (same : Comparable c f initial other)
    (left : Execution c initial es t) (right : Execution f other fs u) :
    es = fs := by
  have first := (correct h left).1
  rw [same.wrapper] at first
  exact paired_records same first (correct h' right).1

theorem public_cost {es fs t u} (h : Invocation c initial) (h' : Invocation f other)
    (same : Comparable c f initial other)
    (left : Execution c initial es t) (right : Execution f other fs u)
    (latency : Event → Nat) : (es.map latency).sum = (fs.map latency).sum := by
  rw [public_trace h h' same left right]

end Discv5.SendMessage.X86_64
