import ImportedProofs.Secp256k1Sign.WhoTransmit
import ImportedProofs.Secp256k1Sign.WhoSealedARM64
import ImportedProofs.Secp256k1Sign.WhoPublishARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure SendCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .send
  back : u.readReg64 .lr = s.pc + 508
  ctx : u.readReg64 .x0 = i.layout.scratch.base
  addr : u.readReg64 .x1 = request i j + 72

theorem Sending.send (h : Sending s i j v) (ip : v.pc = s.pc + 496)
    (l : LinkLayout) :
    SendCall l s i j (invokeSite l .send v) ∧
    ∀ p, held i p → (invokeSite l .send v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_send v
  rw [h.slot] at b
  have pos : (runDecoded sendArgs v).pc = s.pc + 504 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .send)) (runDecoded sendArgs v) =
      ((runDecoded sendArgs v).writeReg64 .lr ((runDecoded sendArgs v).pc + 4)).setPC
        (target l s.pc .send) :=
    call_effect l .send s.pc _ pos
  rw [invokeSite,send_decoded,call]
  generalize runDecoded sendArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a.trans h.work,b⟩,?_⟩
  · change z.pc + 4 = s.pc + 508
    rw [pos,BitVec.add_assoc]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

theorem SendCall.arguments {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {idx : Fin 32} (h : SendCall l s i idx.val u)
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some idx.val)
    (actions : PacketEncode.SameBytes i.mem u.mem i.layout.actions)
    (built : Sealed i keys out u.mem) :
    QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire := by
  have dst : request i idx.val + 72 = (RequestDispatch.selectSlot i.layout idx).endpoint.base :=
    (RequestDispatch.record_endpoint (l := RequestDispatch.selectSlot i.layout idx) (j := idx) rfl).symm
  have q := built.queue valid input w actions
  have payload : Outbound u.mem (RequestDispatch.selectSlot i.layout idx) out.wire :=
    ⟨built.packet.limit,built.packet.output⟩
  exact queue_args (RequestDispatch.selected_valid valid idx) input.core.udp q payload h.ctx (h.addr.trans dst)

end Discv5.OnWhoareyou.ARM64
