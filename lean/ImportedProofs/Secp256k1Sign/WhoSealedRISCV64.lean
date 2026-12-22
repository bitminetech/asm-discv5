import ImportedProofs.Secp256k1Sign.WhoSealed
import ImportedProofs.Secp256k1Sign.WhoPayloadRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
open Discv5.RequestMessage.RISCV64 (Entry Completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : CPU} {i : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

open PacketEncode.RISCV64 (Restored Outcome)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Crypto.Baseline.Address → Prop}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (VirtualState)

private theorem byte_agree {a q : Addr} {m n : Memory} {b : BitVec 8}
    (same : m.read8 q = n.read8 q) :
    (m.write8 a b).read8 q = (n.write8 a b).read8 q := by
  by_cases eq : q = a
  · simp [_root_.Arm64.Memory.write8,_root_.Arm64.Memory.read8,eq]
  · simpa only [_root_.Arm64.Memory.write8,_root_.Arm64.Memory.read8,if_neg eq] using same

private theorem word_agree {a q b : Addr} {m n : Memory} (same : m.read8 q = n.read8 q) :
    (m.write64 a b).read8 q = (n.write64 a b).read8 q := by
  unfold _root_.Arm64.Memory.write64
  iterate 8 apply byte_agree
  exact same

def encoderEntry (l : LinkLayout) (s v : CPU) :=
  entryState l .encode s.pc (encodeArgs.foldl (fun q op => op.step q) v)

theorem MessageCall.to_encoder {tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j p m) (valid : i.layout.Valid i.send)
    (first : Within ⟨(stack m).base,(stack m).size⟩ i.layout.stack)
    (second : Within ⟨(nested m).base,(nested m).size⟩ i.layout.stack)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (unique : ∀ q, held i q → ∀ b, i.layout.stack.Contains b ∨ i.layout.scratch.Contains b →
      p.physical q = p.physical b → q = b)
    (en : Entry p m (target l s.pc .message)) (run : Completed (target l s.pc .message) m n tr)
    (data : ForMessage i pt keys sig (ramView p m))
    (input : i.Valid) (w : waiting i = some j)
    {seen owned : Addr → Prop} (view : VirtualState (translation p seen owned) n v)
    (visible : ∀ q, held i q → seen q)
    : EncodeCall l s i j (encoderEntry l s v) ∧
      PreparedPacket i j pt keys sig (encoderEntry l s v).mem := by
  obtain ⟨active,ip,frame⟩ := h.leave args valid first second start stop unique en run
  obtain ⟨_,call,keep⟩ := active.encode ip l
  have msg := args.result input w en run
  refine ⟨call,data.prepare valid input w msg frame ?_⟩
  intro q hit
  rw [encoderEntry,keep]
  exact word_agree (word_agree (word_agree (view.ram q (visible q hit)).symm))

theorem EncodeCall.leave (h : EncodeCall l s i j u) (valid : i.layout.Valid i.send)
    (input : i.Valid) (w : waiting i = some j) (data : PreparedPacket i j pt keys sig (ramView p m))
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (restore : Restored m n)
    (result : Outcome p (encoder i j) i.layout.frame (OnWhoareyou.packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) m n) :
    let t := encodedTest.step v
    Sending s i j t ∧ t.pc = s.pc + 460 ∧
    PacketEncode.SameBytes (ramView p m) (ramView p n) i.layout.actions ∧
    ∃ out, PacketEncode.reference (OnWhoareyou.packet i j pt keys sig) = .ok out ∧ Sealed i keys out (ramView p n) := by
  obtain ⟨status,rc,run⟩ := result
  obtain ⟨zero,queue,out,ok,done⟩ := data.finish valid input w run
  rw [zero] at rc
  obtain ⟨pc,sp,regs,_⟩ := restore
  have back : m.regs.get? .x1 = some (u.reg 1) := reg_eq (start.gprs 1)
  rw [LogDistance.RISCV64.link,back,Option.getD_some] at pc
  have a2 : m.regs.get? .x2 = some (u.reg 2) := reg_eq (start.gprs 2)
  have b2 : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have a9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have b9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have a18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have b18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have a26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have b26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  have a19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.gprs 19)
  have b19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.gprs 19)
  have a20 : m.regs.get? .x20 = some (u.reg 20) := reg_eq (start.gprs 20)
  have b20 : n.regs.get? .x20 = some (v.reg 20) := reg_eq (stop.gprs 20)
  have pos := (Option.some.inj (stop.pc.symm.trans pc)).trans h.back
  have b10 : n.regs.get? .x10 = some (v.reg 10) := reg_eq (stop.gprs 10)
  have value : v.reg 10#5 = 0#64 := Option.some.inj (b10.symm.trans rc)
  dsimp only
  rw [encoded_check v s.pc pos,value,if_pos (by rfl)]
  exact ⟨⟨(Option.some.inj (b2.symm.trans (sp.trans a2))).trans h.stack,
    (Option.some.inj (b9.symm.trans ((regs 2 (by decide)).trans a9))).trans h.slot,
    (Option.some.inj (b18.symm.trans ((regs 3 (by decide)).trans a18))).trans h.state,
    (Option.some.inj (b26.symm.trans ((regs 11 (by decide)).trans a26))).trans h.work,
    (Option.some.inj (b19.symm.trans ((regs 4 (by decide)).trans a19))).trans h.header,
    (Option.some.inj (b20.symm.trans ((regs 5 (by decide)).trans a20))).trans h.chosen⟩,
    rfl,queue,out,ok,done⟩

end Discv5.OnWhoareyou.RISCV64
