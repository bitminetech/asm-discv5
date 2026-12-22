import ImportedProofs.Secp256k1Sign.WhoAtNonceARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}


open Discv5.Copy.ARM64
open Bucket.ARM64 (write64_bytes)

theorem NonceStart.save {code : Crypto.Baseline.Address → Prop} {xs}
    (h : NonceStart l s i idx keys out u)
    (g : RequestDispatch.Space i.layout i.send code)
    (arch : i.layout.isa = .arm64) (top : i.layout.childSP = s.sp - 96)
    (entry : Entry u) (run : Completed u v xs)
    (access0 : v.mem.canWrite (v.readReg64 .x19 + 124) 1 = true)
    (access1 : (v.mem.write8 (v.readReg64 .x19 + 124) 2).canRead (v.readReg64 (.gpr 28) + 24) 8 = true)
    (access2 : (v.mem.write8 (v.readReg64 .x19 + 124) 2).canWrite (v.readReg64 .x19 + 128) 8 = true) :
    SavedBytes s (invokeSite l .resend v) := by
  obtain ⟨active,ip,moved⟩ := h.call.leave entry run
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  have valid := g.valid
  let a := s.sp - 96 + BitVec.ofNat 64 b
  have owns : i.layout.own = 96 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 0 := by rw [SendMessage.Layout.linkBytes,arch];rfl
  have addr : i.layout.childSP + BitVec.ofNat 64 b = a := by
    rw [top]
  have stack : i.layout.stack.Contains a := addr ▸ child_stack valid b (by omega) (by omega)
  have copied := nonce_frame (j := idx) g moved stack

  apply Eq.trans _ copied
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,arg1,arg2⟩ := prepare_resend v access0 access1 access2
  rw [active.slot,active.work] at mem
  have pos : (runDecoded resendArgs v).pc = s.pc + 552 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .resend)) (runDecoded resendArgs v) =
      ((runDecoded resendArgs v).writeReg64 .lr ((runDecoded resendArgs v).pc + 4)).setPC
        (target l s.pc .resend) :=
    call_effect l .resend s.pc _ pos
  rw [invokeSite,resend_decoded,call]
  generalize runDecoded resendArgs v = z at *
  change z.mem.read8 a = v.mem.read8 a
  change z.mem = stamped i idx.val v.mem at mem
  rw [mem,stamped,write64_bytes]
  apply Eq.trans (b := (marked i idx.val v.mem).read8 a)
  · apply Crypto.ARM64.Imported.read8_of_cell
    apply writeBytes_outside
    rintro ⟨n,hn,eq⟩
    change n < 8 at hn
    exact saved_request valid stack idx 128 n (by omega) eq
  · have off : a ≠ request i idx.val + 124 := by
      simpa using saved_request valid stack idx 124 0 (by decide)
    simp only [marked,Memory.read8,Memory.write8,if_neg off]

end Discv5.OnWhoareyou.ARM64
