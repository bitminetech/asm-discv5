import ImportedProofs.Secp256k1Sign.WhoTransmit
import ImportedProofs.Secp256k1Sign.WhoSealedX86_64
import ImportedProofs.Secp256k1Sign.WhoPublishX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure SendCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .send
  back : u.mem.readSize .q u.regs.rsp = s.rip + 542
  ctx : u.regs.rdi = i.layout.scratch.base
  addr : u.regs.rsi = request i j + 72

theorem Sending.send (h : Sending s i j v) (ip : v.rip = s.rip + 530)
    (ok : canonical (target l s.rip .send) = true) (apart : PushClear s i) :
    SendCall l s i j (invokeSite l .send v) ∧
    ∀ p, held i p → (byteView (invokeSite l .send v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_send v h.live
  rw [show v.regs.get .rbx = _ from h.slot] at b
  have pos : (execute sendArgs v).rip = s.rip + 537 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .send)) (execute sendArgs v) =
      enter l .send s.rip (execute sendArgs v) :=
    call_effect l .send s.rip _ live pos ok
  rw [invokeSite,send_decoded,call]
  generalize execute sendArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a.trans h.work,b⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

theorem SendCall.arguments {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {idx : Fin 32} (h : SendCall l s i idx.val u)
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some idx.val)
    (actions : PacketEncode.SameBytes i.mem (byteView u.mem) i.layout.actions)
    (built : Sealed i keys out (byteView u.mem)) :
    QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire := by
  have dst : request i idx.val + 72 = (RequestDispatch.selectSlot i.layout idx).endpoint.base :=
    (RequestDispatch.record_endpoint (l := RequestDispatch.selectSlot i.layout idx) (j := idx) rfl).symm
  have q := built.queue valid input w actions
  have payload : Outbound (byteView u.mem) (RequestDispatch.selectSlot i.layout idx) out.wire :=
    ⟨built.packet.limit,built.packet.output⟩
  exact queue_args (RequestDispatch.selected_valid valid idx) input.core.udp q payload h.ctx (h.addr.trans dst)

end Discv5.OnWhoareyou.X86_64
