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

open Discv5.SendPacket.X86_64

theorem send_trace (same : Comparable c f initial other)
    (left : Observed c initial .send e) (right : Observed f other .send e') : e = e' := by
  cases left with
  | @send _ a _ _ _ call args encoded step =>
    cases right with
    | @send _ b _ _ _ call' args' encoded' step' =>
      rw [← same.start] at call'
      have o := same.left
      have r := same.right
      have first := encoded.extend o.v (call_stack o.v o.sep call.memory).1
      have second := encoded'.extend r.v (call_stack r.v r.sep call'.memory).1
      have ok := first.ready rfl
      have ok' := second.ready rfl
      have q := queue_args o.v o.udp first.queue ok args.1 args.2
      have q' := queue_args r.v r.udp second.queue ok' args'.1 args'.2
      have size := (q.packet.trans ok.length).trans
        ((congrArg (87 + ·) same.choices.size).trans (q'.packet.trans ok'.length).symm)
      have eq : SamePublic a b := by
        have ctx := args.1.trans args'.1.symm
        refine ⟨call.pc.trans call'.pc.symm,call.sp.trans call'.sp.symm,call.link.trans call'.link.symm,
          args.2.trans args'.2.symm,size,congrArg (· + 6776#64) ctx,
          congrArg (· + 16#64) ctx,
          q.buffer.trans q'.buffer.symm,q.capacity.trans (same.choices.capacity.trans q'.capacity.symm),
          q.used.trans (same.choices.used.trans q'.used.symm)⟩
      cases step with
      | send entry run =>
        cases step' with
        | send entry' run' =>
          rw [← same.links,← same.choices.capacity] at entry'
          exact congrArg Event.send (X86_64.discv5_send_packet.equal.publicTrace
            _ _ _ _ _ _ _ _ entry entry' eq run run')

end Discv5.SendMessage.X86_64
