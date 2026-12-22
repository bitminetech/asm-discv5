import ImportedProofs.Secp256k1Sign.WhoSealed
import ImportedProofs.Secp256k1Sign.WhoPayloadARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.RequestMessage.ARM64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : State} {i : Input} {j : Nat} {l : LinkLayout}

open PacketEncode.ARM64 (Restored Outcome)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Crypto.Baseline.Address → Prop}

theorem MessageCall.to_encoder {tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j u) (valid : i.layout.Valid i.send)
    (first : Within ⟨(stack u).base,(stack u).size⟩ i.layout.stack)
    (second : Within ⟨(nested u).base,(nested u).size⟩ i.layout.stack)
    (access0 : v.mem.canWrite (v.readReg64 (.gpr 28) + 6776 + 16) 8 = true)
    (access1 : (v.mem.write64 (v.readReg64 (.gpr 28) + 6776 + 16) 0).canWrite (v.readReg64 (.gpr 28) + 6776 + 0) 8 = true)
    (access2 : ((v.mem.write64 (v.readReg64 (.gpr 28) + 6776 + 16) 0).write64 (v.readReg64 (.gpr 28) + 6776 + 0) 1304).canWrite (v.readReg64 (.gpr 28) + 6776 + 8) 8 = true)    (en : Entry u) (run : completed u v tr)
    (data : ForMessage i pt keys sig u.mem)
    (input : i.Valid) (w : waiting i = some j)
    : EncodeCall l s i j (invokeSite l .encode v) ∧
      PreparedPacket i j pt keys sig (invokeSite l .encode v).mem := by
  obtain ⟨active,ip,frame⟩ := h.leave args valid first second en run
  obtain ⟨call,keep⟩ := active.encode ip access0 access1 access2 l
  have msg := args.result input w en run
  exact ⟨call,data.prepare valid input w msg frame keep⟩

theorem EncodeCall.leave (h : EncodeCall l s i j u) (valid : i.layout.Valid i.send)
    (input : i.Valid) (w : waiting i = some j) (data : PreparedPacket i j pt keys sig u.mem)
    (restore : Restored u v)
    (result : Outcome (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) u v) :
    let t := runDecoded (block l (.test .encoded)) v
    Sending s i j t ∧ t.pc = s.pc + 496 ∧
    PacketEncode.SameBytes u.mem t.mem i.layout.actions ∧
    ∃ out, PacketEncode.reference (OnWhoareyou.packet i j pt keys sig) = .ok out ∧ Sealed i keys out t.mem := by
  obtain ⟨status,rc,run⟩ := result
  obtain ⟨zero,queue,out,ok,done⟩ := data.finish valid input w run
  rw [zero] at rc
  obtain ⟨pc,sp,live,reg,_⟩ := restore
  have pos : v.pc = s.pc + 492 := pc.trans h.back
  dsimp only
  rw [encoded_check l v s.pc pos,rc,if_pos (by rfl)]
  exact ⟨⟨sp.trans h.stack,live,
    (reg 19 (by decide) (by decide)).trans h.slot,
    (reg 20 (by decide) (by decide)).trans h.state,
    (reg 28 (by decide) (by decide)).trans h.work,
    (reg 21 (by decide) (by decide)).trans h.header,
    (reg 22 (by decide) (by decide)).trans h.chosen⟩,rfl,queue,out,ok,done⟩

end Discv5.OnWhoareyou.ARM64
