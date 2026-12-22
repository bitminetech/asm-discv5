import ImportedProofs.Secp256k1Sign.WhoWire
import ImportedProofs.Discv5RequestDispatch.RISCV64Message

noncomputable section

namespace Discv5.OnWhoareyou.RISCV64
open SendMessage (Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

variable {s t u v : Machine} {i k : Input} {j : Nat} {p : Placement} {base : Address}

structure MessageArgs (i : Input) (j : Nat) (p : Placement) (s : Machine) : Prop where
  source : MessageSource i j (ramView p s)
  work : RequestMessage.RISCV64.scratch s = i.layout.scratch.base
  addr : RequestMessage.RISCV64.request s = request i j

theorem MessageArgs.result {xs} (args : MessageArgs i j p s)
    (valid : i.Valid) (active : waiting i = some j)
    (en : RequestMessage.RISCV64.Entry p s base) (run : RequestMessage.RISCV64.Completed base s t xs) :
    Plaintext i j (ramView p t) := by
  obtain ⟨src,work,addr⟩ := args
  obtain ⟨bytes,enc,read⟩ := RISCV64.discv5_request_message.equal.reference p s base t xs en run
  unfold RequestMessage.RISCV64.destination at read
  rw [work,Reply.RISCV64.bytes_view] at read
  refine src.plaintext valid active ?_ read
  unfold RequestMessage.RISCV64.resultBytes RequestMessage.RISCV64.requestIdValue RequestMessage.RISCV64.requestType RequestMessage.RISCV64.sequence RequestMessage.RISCV64.context at enc
  have ctx : (ramView p s).read64 (i.layout.scratch.base+8#64) = i.layout.state := src.state
  rw [RequestDispatch.RISCV64.read_table (p := p) addr,work,addr,← view_word,← view_word,← view_word,ctx] at enc
  exact enc

theorem message_pair (a : MessageArgs i j p s) (b : MessageArgs k j p u)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (left : RequestMessage.RISCV64.Entry p s base) (right : RequestMessage.RISCV64.Entry p u base)
    (visible : RequestMessage.RISCV64.SamePublic p s u) :
    ∃ t v xs, RequestMessage.RISCV64.Completed base s t xs ∧ RequestMessage.RISCV64.Completed base u v xs ∧
      xs.length ≤ 9600 ∧ Plaintext i j (ramView p t) ∧ Plaintext k j (ramView p v) ∧
      t.regs.get? .PC = v.regs.get? .PC := by
  have eq := RISCV64.discv5_request_message.equal
  obtain ⟨t,xs,run,bound,_⟩ := eq.termination p s base left
  obtain ⟨v,ys,other,_⟩ := eq.termination p u base right
  obtain ⟨same,pc⟩ := eq.publicTrace p base s u t v xs ys left right visible run other
  subst ys
  exact ⟨t,v,xs,run,other,bound,a.result vi wi left run,b.result vk wk right other,pc⟩

end Discv5.OnWhoareyou.RISCV64
