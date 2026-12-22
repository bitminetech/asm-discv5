import ImportedProofs.Secp256k1Sign.WhoTransmitX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.SendPacket.X86_64
open SendMessage (queueRecord queueUsed queue_used_region)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : Cpu} {i : Input} {j : Fin 32} {l : LinkLayout}

variable {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

theorem SendCall.leave {g actual tr} (h : SendCall l s i j.val u)
    (valid : i.layout.Valid i.send)
    (q : QueueArgs u (RequestDispatch.selectSlot i.layout j) i.send out.wire)
    (data : Sealed i keys out (byteView u.mem))
    (prior : PacketEncode.SameBytes i.mem (byteView u.mem) i.layout.actions)
    (apart : ∀ a, held i a ∨ i.layout.actions.Contains a → ¬LocalWrite u a)
    (en : Entry g actual u) (run : Completed u v tr)
    (result : SendPacket.X86_64.Result u v i.send.destination i.send.padding out.wire) :
    Sending s i j.val v ∧ v.rip = s.rip + 542 ∧ Sealed i keys out (byteView v.mem) ∧
    QueueResult i.mem (byteView v.mem) i.layout i.send out.wire := by
  have vj := RequestDispatch.selected_valid valid j
  have sent : QueueResult (byteView u.mem) (byteView v.mem) i.layout i.send out.wire :=
    queue_result (l := RequestDispatch.selectSlot i.layout j) vj q (fun a hit => apart a (.inr hit))
      result
  have abi := _root_.X86_64.discv5_send_packet.equal.abi g actual u v tr en run
  obtain ⟨live,pc,sp,reg⟩ := abi
  have top : v.regs.rsp = s.regs.rsp - 56 := by
    rw [sp,h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  refine ⟨⟨top,live,
    (reg .rbx (by decide)).trans h.slot,
    (reg .rbp (by decide)).trans h.state,
    (reg .r15 (by decide)).trans h.work,
    (reg .r12 (by decide)).trans h.header,
    (reg .r13 (by decide)).trans h.chosen⟩,
    pc.trans h.back,data.keep valid ?_,queue_preserved prior sent⟩
  intro a hit
  have free : ¬i.layout.actions.Contains a := fun bad => hit.elim
    (fun st => valid.stateActions a ⟨st,bad⟩) (fun sc => valid.scratchActions a ⟨sc,bad⟩)
  unfold SendPacket.X86_64.Result at result
  rw [q.capacity,q.used,← enqueue] at result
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

end Discv5.OnWhoareyou.X86_64
