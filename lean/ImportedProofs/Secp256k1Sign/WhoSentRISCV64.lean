import ImportedProofs.Secp256k1Sign.WhoTransmitRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
open Discv5.SendPacket.RISCV64
open SendMessage (queueRecord queueUsed queue_used_region)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : CPU} {i : Input} {j : Fin 32} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

variable {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}

theorem SendCall.leave {actual tr} (h : SendCall l s i j.val u)
    (valid : i.layout.Valid i.send)
    (q : QueueArgs m p (RequestDispatch.selectSlot i.layout j) i.send out.wire)
    (data : Sealed i keys out (ramView p m))
    (prior : PacketEncode.SameBytes i.mem (ramView p m) i.layout.actions)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (apart : ∀ a, held i a ∨ i.layout.actions.Contains a → ¬privatePhysical p m (p.physical a))
    (distinct : ∀ x y, i.layout.actions.Contains x → held i y ∨ i.layout.actions.Contains y →
      p.physical x = p.physical y → x = y)
    (en : Entry p actual m (target l s.pc .send)) (run : Completed (target l s.pc .send) m n tr)
    (result : SendPacket.RISCV64.Result p m n i.send.destination i.send.padding out.wire) :
    Sending s i j.val v ∧ v.pc = s.pc + 470 ∧ Sealed i keys out (ramView p n) ∧
    QueueResult i.mem (ramView p n) i.layout i.send out.wire := by
  have vj := RequestDispatch.selected_valid valid j
  have sent : QueueResult (ramView p m) (ramView p n) i.layout i.send out.wire :=
    queue_result (l := RequestDispatch.selectSlot i.layout j) vj q ⟨data.packet.limit,data.packet.output⟩ (fun a hit => apart a (.inr hit))
      (fun x y hx hy => distinct x y hx (.inr hy)) result
  have abi := _root_.RISCV64.discv5_send_packet.equal.abi p actual m (target l s.pc .send) n tr en run
  obtain ⟨pc,sp,regs⟩ := abi
  have back : m.regs.get? .x1 = some (u.reg 1) := reg_eq (start.gprs 1)
  rw [LogDistance.RISCV64.link,back,Option.getD_some] at pc
  have a2 : m.regs.get? .x2 = some (u.reg 2) := reg_eq (start.gprs 2)
  have b2 : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have a9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have b9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have a18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have b18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have a26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have b26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  have a19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.gprs 19)
  have b19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.gprs 19)
  have a20 : m.regs.get? .x20 = some (u.reg 20) := reg_eq (start.gprs 20)
  have b20 : n.regs.get? .x20 = some (v.reg 20) := reg_eq (stop.gprs 20)
  refine ⟨⟨(Option.some.inj (b2.symm.trans (sp.trans a2))).trans h.stack,
    (Option.some.inj (b9.symm.trans ((regs 2 (by decide)).trans a9))).trans h.slot,
    (Option.some.inj (b18.symm.trans ((regs 3 (by decide)).trans a18))).trans h.state,
    (Option.some.inj (b26.symm.trans ((regs 11 (by decide)).trans a26))).trans h.work,
    (Option.some.inj (b19.symm.trans ((regs 4 (by decide)).trans a19))).trans h.header,
    (Option.some.inj (b20.symm.trans ((regs 5 (by decide)).trans a20))).trans h.chosen⟩,
    (Option.some.inj (stop.pc.symm.trans pc)).trans h.back,data.keep valid ?_,queue_preserved prior sent⟩
  intro a hit
  have free : ¬i.layout.actions.Contains a := fun bad => hit.elim
    (fun st => valid.stateActions a ⟨st,bad⟩) (fun sc => valid.scratchActions a ⟨sc,bad⟩)
  unfold SendPacket.RISCV64.Result expected at result
  rw [q.capacity,q.used,← enqueue] at result
  by_cases room : sendLength out.wire ≤ i.send.capacity - 24 - i.send.used
  · rw [queue_fits room] at result
    obtain ⟨record,used⟩ := queue_regions q
    have sep : ¬outputPhysical p m (p.physical a) := by
      rintro ⟨b,write,eq⟩
      rw [record,used] at write
      have inQueue : i.layout.actions.Contains b := write.elim
        ((queue_record_region valid data.packet room).2.1.2 b) ((queue_used_region valid).2.2 b)
      exact free (distinct b a inQueue (.inl hit) eq ▸ inQueue)
    exact congrArg (fun x => Option.getD x 0) (result.2 _ (apart a (.inl hit)) sep)
  · rw [queue_short (wire := out.wire) (i := i.send) (Nat.lt_of_not_le room)] at result
    exact congrArg (fun x => Option.getD x 0) (result _ (apart a (.inl hit)))

end Discv5.OnWhoareyou.RISCV64
