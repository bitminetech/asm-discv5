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

open Discv5.SendPacket.RISCV64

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
      have work : Action.RISCV64.argScratch a = l.scratch.base := by
        unfold Action.RISCV64.argScratch
        rw [args.1]
        rfl
      have work' : Action.RISCV64.argScratch b = l.scratch.base := by
        unfold Action.RISCV64.argScratch
        rw [args'.1]
        rfl
      have dest : targetPointer a = l.endpoint.base := by unfold targetPointer; rw [args.2]; rfl
      have dest' : targetPointer b = l.endpoint.base := by unfold targetPointer; rw [args'.2]; rfl
      have q := queue_args o.v o.udp first.queue ok work dest
      have q' := queue_args r.v r.udp second.queue ok' work' dest'
      have size := (q.packet.trans ok.length).trans
        ((congrArg (87 + ·) same.choices.size).trans (q'.packet.trans ok'.length).symm)
      have eq : SamePublic p p a b := by
        refine ⟨?_,?_,work.trans work'.symm,dest.trans dest'.symm,size,
          q.buffer.trans q'.buffer.symm,q.capacity.trans (same.choices.capacity.trans q'.capacity.symm),
          q.used.trans (same.choices.used.trans q'.used.symm)⟩
        · unfold stackPointer
          rw [call.sp,call'.sp]
        · unfold link
          rw [call.link,call'.link]
      cases step with
      | send entry run =>
        cases step' with
        | send entry' run' =>
          rw [← same.base] at entry' run'
          exact congrArg Event.send (RISCV64.discv5_send_packet.equal.publicTrace
            _ _ _ _ _ _ _ _ _ _ _ entry entry' eq run run')

end Discv5.SendMessage.RISCV64
