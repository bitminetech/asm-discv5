import ImportedProofs.Secp256k1Sign.WhoTransmitARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.SendPacket.ARM64
open SendMessage (queueRecord queueUsed queue_used_region)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : State} {i : Input} {j : Fin 32} {l : LinkLayout}

variable {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

theorem SendCall.leave {actual tr} (h : SendCall l s i j.val u)
    (valid : i.layout.Valid i.send)
    (q : QueueArgs u (RequestDispatch.selectSlot i.layout j) i.send out.wire)
    (data : Sealed i keys out u.mem)
    (prior : PacketEncode.SameBytes i.mem u.mem i.layout.actions)
    (apart : ∀ a, held i a ∨ i.layout.actions.Contains a → ¬LocalWrite u a)
    (en : Entry actual u) (run : Completed u v tr)
    (result : SendPacket.ARM64.Result u v i.send.destination i.send.padding out.wire) :
    Sending s i j.val v ∧ v.pc = s.pc + 508 ∧ Sealed i keys out v.mem ∧
    QueueResult i.mem v.mem i.layout i.send out.wire := by
  have vj := RequestDispatch.selected_valid valid j
  have sent : QueueResult u.mem v.mem i.layout i.send out.wire :=
    queue_result (l := RequestDispatch.selectSlot i.layout j) vj q (fun a hit => apart a (.inr hit))
      result
  have abi := _root_.ARM64.discv5_send_packet.equal.abi actual u v tr en run
  obtain ⟨live,pc,sp,reg⟩ := abi
  refine ⟨⟨sp.trans h.stack,live,
    (reg 19 (by decide) (by decide)).trans h.slot,
    (reg 20 (by decide) (by decide)).trans h.state,
    (reg 28 (by decide) (by decide)).trans h.work,
    (reg 21 (by decide) (by decide)).trans h.header,
    (reg 22 (by decide) (by decide)).trans h.chosen⟩,
    pc.trans h.back,data.keep valid ?_,queue_preserved prior sent⟩
  intro a hit
  have free : ¬i.layout.actions.Contains a := fun bad => hit.elim
    (fun st => valid.stateActions a ⟨st,bad⟩) (fun sc => valid.scratchActions a ⟨sc,bad⟩)
  unfold SendPacket.ARM64.Result at result
  rw [q.capacity,q.used,← enqueue] at result
  apply Crypto.ARM64.Imported.read8_of_cell
  by_cases room : sendLength out.wire ≤ i.send.capacity - 24 - i.send.used
  · rw [queue_fits room] at result
    obtain ⟨record,used⟩ := queue_regions q
    apply result.2 a (apart a (.inl hit))
    · rw [record]
      exact fun bad => free ((queue_record_region valid data.packet room).2.1.2 a bad)
    · rw [used]
      exact fun bad => free ((queue_used_region valid).2.2 a bad)
  · rw [queue_short (wire := out.wire) (i := i.send) (Nat.lt_of_not_le room)] at result
    exact result a (apart a (.inl hit))

end Discv5.OnWhoareyou.ARM64
