import ImportedProofs.Secp256k1Sign.WhoSendPairX86_64
import ImportedProofs.Secp256k1Sign.WhoDeadlineX86_64
import ImportedProofs.Secp256k1Sign.WhoNonceFrame

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}



open Discv5.SendPacket.X86_64 (Transcript)
open Discv5.Copy.X86_64
variable {x y : Cpu} {tr : Transcript}

theorem AtSend.events (a : AtSend s i j pt keys sig u) (b : AtSend t k j qt keys' sig' v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (l : LinkLayout) :
    invokeEvents l .send u = invokeEvents l .send v :=
  (plain_send l).events pc sp a.pc b.pc a.active.stack b.active.stack a.active.live b.active.live

theorem AfterSend.events (a : AfterSend s i idx keys out u x tr)
    (b : AfterSend t k idx keys' other v y tr)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (l : LinkLayout) :
    invokeEvents l .copyNonce x = invokeEvents l .copyNonce y :=
  (plain_copy_nonce l).events pc sp a.pc b.pc a.active.stack b.active.stack a.active.live b.active.live

structure NonceStart (l : LinkLayout) (s : Cpu) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (u : Cpu) : Prop where
  call : NonceCopy l s i idx.val u
  data : Sealed i keys out (byteView u.mem)
  queue : QueueResult i.mem (byteView u.mem) i.layout i.send out.wire
  saved : RecordBuild.X86_64.Saved s u

attribute [local irreducible] invokeSite

theorem AfterSend.nonce (h : AfterSend s i idx keys out u v tr)
    (valid : i.layout.Valid i.send)
    (ok : canonical (target l s.rip .copyNonce) = true) (apart : PushSafe s i) :
    NonceStart l s i idx keys out (invokeSite l .copyNonce v) := by
  obtain ⟨call,same⟩ := h.active.copy_nonce h.pc ok (fun q hit => apart q (.inl hit))
  refine ⟨call,h.data.keep valid same,?_,?_⟩
  all_goals
    obtain ⟨ip,sp,mem,live,_⟩ := plain_copy_nonce l v _ h.active.live h.pc
    have eq : (invokeSite l .copyNonce v).mem =
        v.mem.writeSize .q (s.regs.rsp - 64) (s.rip + 561) := by
      unfold invokeSite
      have call : execute (block l (.call .copyNonce)) (execute (block l (.args .copyNonce)) v) =
          enter l .copyNonce s.rip (execute (block l (.args .copyNonce)) v) := call_effect l .copyNonce _ _ live ip ok
      rw [call,enter]
      have stack : v.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
        rw [show v.regs.get .rsp = _ from h.active.stack,BitVec.sub_sub]
        rfl
      dsimp only
      rw [mem,sp,stack]
      rfl
  · apply h.queue.keep valid h.data.packet
    refine ⟨valid.actions.1,?_⟩
    intro q hit
    rw [eq,byteView_read,byteView_read,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact apart q (.inr hit)
  · intro b hb
    rw [eq,saved_push _ _ _ _ hb]
    exact h.saved b hb

theorem NonceStart.pair {g f : Grants} (a : NonceStart l s i idx keys out u)
    (b : NonceStart l t k idx keys' other v)
    (left : Entry g u) (right : Entry f v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) :
    ∃ x y xs, Completed u x xs ∧ Completed v y xs ∧ xs.length ≤ 16 := by
  obtain ⟨x,y,xs,one,two,_,_,bound⟩ := copy_pair left right (a.call.same b.call pc sp pub)
  rw [a.call.len] at bound
  exact ⟨x,y,xs,one,two,le_of_eq bound⟩

end Discv5.OnWhoareyou.X86_64
