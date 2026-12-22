import ImportedProofs.Secp256k1Sign.WhoSendPublic
import ImportedProofs.Secp256k1Sign.WhoSendKeepX86_64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairX86_64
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



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}


open Discv5.SendPacket.X86_64 (Completed Entry LocalWrite Transcript Grants)
variable {x y : Cpu} {actual : Nat} {tr : Transcript} {g : Grants}
attribute [local irreducible] PacketEncode.reference invokeSite

structure SendStart (l : LinkLayout) (s : Cpu) (i : Input) (idx : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (out : PacketEncode.Output)
    (u : Cpu) : Prop where
  valid : i.layout.Valid i.send
  input : i.Valid
  pending : waiting i = some idx.val
  call : SendCall l s i idx.val u
  args : QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire
  reference : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out
  data : Sealed i keys out (byteView u.mem)
  queue : PacketEncode.SameBytes i.mem (byteView u.mem) i.layout.actions
  saved : RecordBuild.X86_64.Saved s u

theorem AtSend.issue (h : AtSend s i idx.val pt keys sig v)
    (input : i.Valid) (pending : waiting i = some idx.val)
    (ok : canonical (target l s.rip .send) = true) (apart : PushClear s i) :
    ∃ out, SendStart l s i idx pt keys sig out (invokeSite l .send v) := by
  obtain ⟨out,ref,data⟩ := h.sealed
  obtain ⟨call,same⟩ := h.active.send h.pc ok apart
  have sent := data.keep h.kept.valid same
  have kept := h.kept.invoke (plain_send l) h.pc h.active.stack h.active.live ok
  exact ⟨out,h.kept.valid,input,pending,call,call.arguments h.kept.valid input pending kept.queue sent,
    ref,sent,kept.queue,kept.saved⟩

structure SendRights (g : Grants) (actual : Nat) (s : Cpu) (i : Input) (u : Cpu) : Prop where
  arch : i.layout.isa = .x86_64
  top : i.layout.childSP = s.regs.rsp - 64
  apart : ∀ a, held i a ∨ i.layout.actions.Contains a → ¬LocalWrite u a
  entry : Entry g actual u

structure AfterSend (s : Cpu) (i : Input) (idx : Fin 32) (keys : SessionKeys) (out : PacketEncode.Output)
    (u x : Cpu) (tr : Transcript) : Prop where
  run : Completed u x tr
  active : Sending s i idx.val x
  pc : x.rip = s.rip + 542
  data : Sealed i keys out (byteView x.mem)
  queue : QueueResult i.mem (byteView x.mem) i.layout i.send out.wire
  saved : RecordBuild.X86_64.Saved s x

theorem SendStart.advance (h : SendStart l s i idx pt keys sig out u)
    (rights : SendRights g actual s i u) (run : Completed u x tr)
    (effect : SendPacket.X86_64.Result u x i.send.destination i.send.padding out.wire) :
    AfterSend s i idx keys out u x tr := by
  obtain ⟨active,ip,data,queue⟩ := h.call.leave h.valid h.args h.data h.queue rights.apart rights.entry run effect
  exact ⟨run,active,ip,data,queue,h.call.save h.valid rights.arch rights.top h.args h.data h.saved effect⟩

theorem SendStart.pair (a : SendStart l s i idx pt keys sig out u)
    (b : SendStart l t k idx qt keys' sig' other v)
    (left : SendRights g actual s i u) (right : SendRights g actual t k v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SendPublic i k idx.val) :
    ∃ x y tr, AfterSend s i idx keys out u x tr ∧ AfterSend t k idx keys' other v y tr ∧
      tr.length ≤ 2740 := by
  have same := a.call.same b.call a.args b.args a.input b.input a.pending b.pending
    a.reference b.reference pc sp pub
  have rhs := b.args
  rw [← pub.layout] at rhs
  obtain ⟨x,y,tr,one,two,bound,r1,r2⟩ := send_pair a.args rhs left.entry right.entry same
  exact ⟨x,y,tr,a.advance left one r1,b.advance right two r2,bound⟩

end Discv5.OnWhoareyou.X86_64
