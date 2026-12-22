import ImportedProofs.Secp256k1Sign.WhoSealed
import ImportedProofs.Secp256k1Sign.WhoPayloadX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Discv5.RequestMessage.X86_64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}

open PacketEncode.X86_64 (Restored Outcome)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Crypto.Baseline.Address → Prop}

theorem MessageCall.to_encoder {g tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j u) (valid : i.layout.Valid i.send)
    (first : Within ⟨(stack u).base,(stack u).size⟩ i.layout.stack)
    (second : Within ⟨(nested u).base,(nested u).size⟩ i.layout.stack)
    (ok : canonical (target l s.rip .encode) = true) (apart : PushClear s i)
    (en : Entry g u) (run : completed u v tr)
    (data : ForMessage i pt keys sig (byteView u.mem))
    (input : i.Valid) (w : waiting i = some j)
    : EncodeCall l s i j (invokeSite l .encode v) ∧
      PreparedPacket i j pt keys sig (byteView (invokeSite l .encode v).mem) := by
  obtain ⟨active,ip,frame⟩ := h.leave args valid first second en run
  obtain ⟨call,keep⟩ := active.encode ip ok apart
  have msg := args.result input w en run
  exact ⟨call,data.prepare valid input w msg frame keep⟩

theorem EncodeCall.leave (h : EncodeCall l s i j u) (valid : i.layout.Valid i.send)
    (input : i.Valid) (w : waiting i = some j) (data : PreparedPacket i j pt keys sig (byteView u.mem))
    (exitPC : canonical (s.rip + 593) = true)
    (restore : Restored u v)
    (result : Outcome (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) u v) :
    let t := execute (block l (.test .encoded)) v
    Sending s i j t ∧ t.rip = s.rip + 530 ∧
    PacketEncode.SameBytes (byteView u.mem) (byteView t.mem) i.layout.actions ∧
    ∃ out, PacketEncode.reference (OnWhoareyou.packet i j pt keys sig) = .ok out ∧ Sealed i keys out (byteView t.mem) := by
  obtain ⟨status,rc,run⟩ := result
  obtain ⟨zero,queue,out,ok,done⟩ := data.finish valid input w run
  rw [zero] at rc
  obtain ⟨pc,sp,live,⟨slot,state,header,chosen,_,work⟩,_⟩ := restore
  have pos : v.rip = s.rip + 525 := pc.trans h.back
  obtain ⟨step,active,regs,mem,_⟩ := encoded_check l v s.rip live pos exitPC
  rw [rc,if_pos rfl] at step
  dsimp only
  rw [mem]
  refine ⟨⟨?_,active,?_,?_,?_,?_,?_⟩,step,queue,out,ok,done⟩
  · rw [regs,sp,h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · rw [regs]; exact slot.trans h.slot
  · rw [regs]; exact state.trans h.state
  · rw [regs]; exact work.trans h.work
  · rw [regs]; exact header.trans h.header
  · rw [regs]; exact chosen.trans h.chosen

end Discv5.OnWhoareyou.X86_64
