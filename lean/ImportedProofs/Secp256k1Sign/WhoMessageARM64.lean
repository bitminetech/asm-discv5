import ImportedProofs.Secp256k1Sign.WhoWire
import ImportedProofs.Discv5RequestDispatch.ARM64Message

namespace Discv5.OnWhoareyou.ARM64
open SendMessage (Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

variable {s t u v : State} {i k : Input} {j : Nat}

structure MessageArgs (i : Input) (j : Nat) (s : State) : Prop where
  source : MessageSource i j s.mem
  work : RequestMessage.ARM64.scratch s = i.layout.scratch.base
  addr : RequestMessage.ARM64.request s = request i j

theorem MessageArgs.result {xs} (args : MessageArgs i j s)
    (valid : i.Valid) (active : waiting i = some j)
    (en : RequestMessage.ARM64.Entry s) (run : RequestMessage.ARM64.completed s t xs) :
    Plaintext i j t.mem := by
  obtain ⟨src,work,addr⟩ := args
  obtain ⟨bytes,enc,read⟩ := ARM64.discv5_request_message.equal.reference s t xs en run
  unfold RequestMessage.ARM64.destination at read
  rw [work] at read
  refine src.plaintext valid active ?_ read
  unfold RequestMessage.ARM64.resultBytes RequestMessage.ARM64.requestIdValue RequestMessage.ARM64.requestType RequestMessage.ARM64.sequence RequestMessage.ARM64.context at enc
  have ctx : s.mem.read64 (i.layout.scratch.base+8#64) = i.layout.state := src.state
  rw [RequestDispatch.ARM64.read_table addr,work,addr,ctx] at enc
  exact enc

theorem message_pair (a : MessageArgs i j s) (b : MessageArgs k j u)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (left : RequestMessage.ARM64.Entry s) (right : RequestMessage.ARM64.Entry u)
    (visible : RequestMessage.ARM64.SamePublic s u) :
    ∃ t v xs, RequestMessage.ARM64.completed s t xs ∧ RequestMessage.ARM64.completed u v xs ∧
      xs.length ≤ 6800 ∧ Plaintext i j t.mem ∧ Plaintext k j v.mem ∧
      t.pc = v.pc := by
  have eq := ARM64.discv5_request_message.equal
  obtain ⟨t,xs,run,bound,_⟩ := eq.termination s left
  obtain ⟨v,ys,other,_⟩ := eq.termination u right
  obtain ⟨same,pc⟩ := eq.publicTrace s u t v xs ys left right visible run other
  subst ys
  exact ⟨t,v,xs,run,other,bound,a.result vi wi left run,b.result vk wk right other,pc⟩

end Discv5.OnWhoareyou.ARM64
