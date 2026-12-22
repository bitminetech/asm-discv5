import ImportedProofs.Secp256k1Sign.WhoWire
import ImportedProofs.Discv5RequestDispatch.X86_64Message

namespace Discv5.OnWhoareyou.X86_64
open SendMessage (Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {auth aux : MsgFinish.X86_64.Authority}

structure MessageArgs (i : Input) (j : Nat) (s : Cpu) : Prop where
  source : MessageSource i j (byteView s.mem)
  work : RequestMessage.X86_64.scratch s = i.layout.scratch.base
  addr : RequestMessage.X86_64.request s = request i j

theorem MessageArgs.result {xs} (args : MessageArgs i j s)
    (valid : i.Valid) (active : waiting i = some j)
    (en : RequestMessage.X86_64.Entry auth s) (run : RequestMessage.X86_64.completed s t xs) :
    Plaintext i j (byteView t.mem) := by
  obtain ⟨src,work,addr⟩ := args
  obtain ⟨bytes,enc,read⟩ := X86_64.discv5_request_message.equal.reference auth s t xs en run
  unfold RequestMessage.X86_64.destination at read
  rw [work,Reply.X86_64.bytes_view] at read
  refine src.plaintext valid active ?_ read
  unfold RequestMessage.X86_64.resultBytes RequestMessage.X86_64.requestIdValue RequestMessage.X86_64.requestType RequestMessage.X86_64.sequence RequestMessage.X86_64.context at enc
  have ctx : (byteView s.mem).read64 (i.layout.scratch.base+8#64) = i.layout.state := src.state
  rw [RequestDispatch.X86_64.read_table addr,work,addr,byteView_read64,byteView_read64,byteView_read64,ctx] at enc
  exact enc

theorem message_pair (a : MessageArgs i j s) (b : MessageArgs k j u)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (left : RequestMessage.X86_64.Entry auth s) (right : RequestMessage.X86_64.Entry aux u)
    (visible : RequestMessage.X86_64.SamePublic s u) :
    ∃ t v xs, RequestMessage.X86_64.completed s t xs ∧ RequestMessage.X86_64.completed u v xs ∧
      xs.length ≤ 1750 ∧ Plaintext i j (byteView t.mem) ∧ Plaintext k j (byteView v.mem) ∧
      t.rip = v.rip := by
  have eq := X86_64.discv5_request_message.equal
  obtain ⟨t,xs,run,bound,_⟩ := eq.termination auth s left
  obtain ⟨v,ys,other,_⟩ := eq.termination aux u right
  obtain ⟨same,pc⟩ := eq.publicTrace auth aux s u t v xs ys left right visible run other
  subst ys
  exact ⟨t,v,xs,run,other,bound,a.result vi wi left run,b.result vk wk right other,pc⟩

end Discv5.OnWhoareyou.X86_64
