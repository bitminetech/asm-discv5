import ImportedProofs.Secp256k1Sign.WhoSendPublic
import ImportedProofs.Secp256k1Sign.WhoSendKeepARM64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairARM64
import ImportedProofs.Secp256k1Sign.WhoSealedARM64
import ImportedProofs.Secp256k1Sign.WhoPublishARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}


open Discv5.SendPacket.ARM64 (Completed Entry LocalWrite Transcript executionBound)
variable {x y : State} {actual : Nat} {tr : Transcript}
attribute [local irreducible] PacketEncode.reference invokeSite

structure SendStart (l : LinkLayout) (s : State) (i : Input) (idx : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (out : PacketEncode.Output)
    (u : State) : Prop where
  valid : i.layout.Valid i.send
  input : i.Valid
  pending : waiting i = some idx.val
  call : SendCall l s i idx.val u
  args : QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire
  reference : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out
  data : Sealed i keys out u.mem
  queue : PacketEncode.SameBytes i.mem u.mem i.layout.actions
  saved : SavedBytes s u

theorem AtSend.issue (h : AtSend s i idx.val pt keys sig v)
    (input : i.Valid) (pending : waiting i = some idx.val)
    (valid : i.layout.Valid i.send) (l : LinkLayout) :
    ∃ out, SendStart l s i idx pt keys sig out (invokeSite l .send v) := by
  obtain ⟨out,ref,data⟩ := h.sealed
  obtain ⟨call,same⟩ := h.active.send h.pc l
  have sent := data.keep valid same
  have a := plain_send l v _ h.pc
  have eq : (invokeSite l .send v).mem = v.mem := by
    unfold invokeSite
    rw [show block l (.call .send) = [branch l .send] from rfl,call_effect _ _ _ _ a.1]
    exact a.2.2.1
  have queue : PacketEncode.SameBytes i.mem (invokeSite l .send v).mem i.layout.actions := by
    rw [eq];exact h.queue
  refine ⟨out,valid,input,pending,call,call.arguments valid input pending queue sent,ref,sent,queue,?_⟩
  unfold SavedBytes
  rw [eq]
  exact h.saved

structure SendRights (actual : Nat) (s : State) (i : Input) (u : State) : Prop where
  arch : i.layout.isa = .arm64
  top : i.layout.childSP = s.sp - 96
  apart : ∀ a, held i a ∨ i.layout.actions.Contains a → ¬LocalWrite u a
  entry : Entry actual u

structure AfterSend (s : State) (i : Input) (idx : Fin 32) (keys : SessionKeys) (out : PacketEncode.Output)
    (u x : State) (tr : Transcript) : Prop where
  run : Completed u x tr
  active : Sending s i idx.val x
  pc : x.pc = s.pc + 508
  data : Sealed i keys out x.mem
  queue : QueueResult i.mem x.mem i.layout i.send out.wire
  saved : SavedBytes s x

theorem SendStart.advance (h : SendStart l s i idx pt keys sig out u)
    (rights : SendRights actual s i u) (run : Completed u x tr)
    (effect : SendPacket.ARM64.Result u x i.send.destination i.send.padding out.wire) :
    AfterSend s i idx keys out u x tr := by
  obtain ⟨active,ip,data,queue⟩ := h.call.leave h.valid h.args h.data h.queue rights.apart rights.entry run effect
  exact ⟨run,active,ip,data,queue,h.call.save h.valid rights.arch rights.top h.args h.data h.saved effect⟩

theorem SendStart.pair (a : SendStart l s i idx pt keys sig out u)
    (b : SendStart l t k idx qt keys' sig' other v)
    (left : SendRights actual s i u) (right : SendRights actual t k v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SendPublic i k idx.val) :
    ∃ x y tr, AfterSend s i idx keys out u x tr ∧ AfterSend t k idx keys' other v y tr ∧
      tr.length ≤ executionBound u := by
  have same := a.call.same b.call a.args b.args a.input b.input a.pending b.pending
    a.reference b.reference pc sp pub
  have rhs := b.args
  rw [← pub.layout] at rhs
  obtain ⟨x,y,tr,one,two,bound,r1,r2⟩ := send_pair a.args rhs left.entry right.entry same
  exact ⟨x,y,tr,a.advance left one r1,b.advance right two r2,bound⟩

end Discv5.OnWhoareyou.ARM64
