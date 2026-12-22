import ImportedProofs.Secp256k1Sign.WhoSendPairARM64
import ImportedProofs.Secp256k1Sign.WhoDeadlineARM64
import ImportedProofs.Secp256k1Sign.WhoNonceFrame

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}



open Discv5.SendPacket.ARM64 (Transcript)
open Discv5.Copy.ARM64
variable {x y : State} {tr : Transcript}

theorem AtSend.events (a : AtSend s i j pt keys sig u) (b : AtSend t k j qt keys' sig' v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (l : LinkLayout) :
    invokeEvents l .send u = invokeEvents l .send v :=
  (plain_send l).events pc sp a.pc b.pc a.active.stack b.active.stack

theorem AfterSend.events (a : AfterSend s i idx keys out u x tr)
    (b : AfterSend t k idx keys' other v y tr)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (l : LinkLayout) :
    invokeEvents l .copyNonce x = invokeEvents l .copyNonce y :=
  (plain_copy_nonce l).events pc sp a.pc b.pc a.active.stack b.active.stack

structure NonceStart (l : LinkLayout) (s : State) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (u : State) : Prop where
  call : NonceCopy l s i idx.val u
  data : Sealed i keys out u.mem
  queue : QueueResult i.mem u.mem i.layout i.send out.wire
  saved : SavedBytes s u

attribute [local irreducible] invokeSite

theorem AfterSend.nonce (h : AfterSend s i idx keys out u v tr)
    (valid : i.layout.Valid i.send)
    (l : LinkLayout) :
    NonceStart l s i idx keys out (invokeSite l .copyNonce v) := by
  obtain ⟨call,same⟩ := h.active.copy_nonce h.pc l
  refine ⟨call,h.data.keep valid same,?_,?_⟩
  all_goals
    have arg := plain_copy_nonce l v _ h.pc
    have eq : (invokeSite l .copyNonce v).mem = v.mem := by
      unfold invokeSite
      rw [show block l (.call .copyNonce) = [branch l .copyNonce] from rfl,call_effect _ _ _ _ arg.1]
      exact arg.2.2.1
  · rw [eq]
    exact h.queue
  · unfold SavedBytes
    rw [eq]
    exact h.saved

theorem NonceStart.pair (a : NonceStart l s i idx keys out u)
    (b : NonceStart l t k idx keys' other v)
    (left : Entry u) (right : Entry v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) :
    ∃ x y xs, Completed u x xs ∧ Completed v y xs ∧ xs.length ≤ 64 := by
  obtain ⟨x,y,xs,one,two,_,_,bound⟩ := copy_pair left right (a.call.same b.call pc sp pub)
  rw [a.call.len] at bound
  exact ⟨x,y,xs,one,two,bound⟩

end Discv5.OnWhoareyou.ARM64
