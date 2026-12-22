import ImportedProofs.Secp256k1Sign.WhoAtNonceX86_64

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


open Discv5.Copy.X86_64
open Crypto.HMACSHA256.X86_64 (savedBase)

theorem NonceStart.save {code : Crypto.Baseline.Address → Prop} {auth xs}
    (h : NonceStart l s i idx keys out u)
    (g : RequestDispatch.Space i.layout i.send code)
    (arch : i.layout.isa = .x86_64) (top : i.layout.childSP = s.regs.rsp - 64)
    (entry : Entry auth u) (run : Completed u v xs)
    (ok : canonical (target l s.rip .resend) = true) :
    RecordBuild.X86_64.Saved s (invokeSite l .resend v) := by
  obtain ⟨active,ip,moved⟩ := h.call.leave entry run
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  have valid := g.valid
  let a := savedBase s + BitVec.ofNat 64 b
  have owns : i.layout.own = 72 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 8 := by rw [SendMessage.Layout.linkBytes,arch];rfl
  have addr : i.layout.childSP + BitVec.ofNat 64 (16+b) = a := by
    rw [top,BitVec.ofNat_add]
    change _ = s.regs.rsp - 48#64 + _
    bv_omega
  have stack : i.layout.stack.Contains a := addr ▸ child_stack valid (16+b) (by omega) (by omega)
  have copied := nonce_frame (j := idx) g moved stack
  rw [byteView_read,byteView_read] at copied
  apply Eq.trans _ copied
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,arg1,arg2⟩ := prepare_resend v active.live
  rw [show v.regs.get .rbx = _ from active.slot,show v.regs.get .r15 = _ from active.work] at mem
  have pos : (execute resendArgs v).rip = s.rip + 588 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .resend)) (execute resendArgs v) =
      enter l .resend s.rip (execute resendArgs v) :=
    call_effect l .resend s.rip _ live pos ok
  rw [invokeSite,resend_decoded,call]
  generalize execute resendArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from active.stack,BitVec.sub_sub]; rfl
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read a = v.mem.read a
  change z.mem = stampBytes i idx.val v.mem at mem
  rw [st,mem,saved_push _ _ _ _ hb,stampBytes,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  · rw [markBytes,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    intro n hn
    change n < 1 at hn
    exact saved_request valid stack idx 124 n (by omega)
  · intro n hn
    change n < 8 at hn
    exact saved_request valid stack idx 128 n (by omega)

end Discv5.OnWhoareyou.X86_64
