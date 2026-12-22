import ImportedProofs.Secp256k1Sign.WhoPutPairX86_64
import ImportedProofs.Secp256k1Sign.WhoFlowX86_64
import ImportedProofs.Secp256k1Sign.WhoFlagFrame

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Random.X86_64 (output ABI)

set_option maxRecDepth 42000
set_option maxHeartbeats 2000000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

open Crypto.X86_64 (byteView byteView_read byteView_write64)

open Crypto.HMACSHA256.X86_64 (savedBase)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33}
variable {keys keys' : SessionKeys} {sig sig' : ByteArray}
open Crypto.ARM64.Imported (read8_of_cell)

theorem Intact.local_write (h : Intact s i u)
    (keep : ∀ q, ¬held i q → (byteView v.mem).read8 q = (byteView u.mem).read8 q) : Intact s i v := by
  refine ⟨h.valid,h.free,h.actions,h.queue.trans ⟨h.valid.actions.1,?_⟩,?_⟩
  · intro q hit
    exact keep q (actions_free h.valid hit)
  · intro b hb
    exact (keep _ (h.free b hb)).trans (h.saved b hb)

theorem Intact.flag (h : Intact s i u)
    (eq : (byteView v.mem) = flagged i (byteView u.mem)) : Intact s i v := by
  apply h.local_write
  intro q off
  rw [eq]
  exact read8_of_cell q (flagged_frame h.valid _ q off)

theorem AfterPut.iv (h : AfterPut s i j keys u v)
    (input : i.Valid) (offer : Offer i j pt keys sig (byteView u.mem))
    (ok : canonical (target l s.rip .drawIV) = true) (apart : PushClear s i) :
    SampleCall l s i j .iv 319 (invokeSite l .drawIV v) ∧
    ReadyIV i pt keys sig (byteView (invokeSite l .drawIV v).mem) ∧ Intact s i (invokeSite l .drawIV v) := by
  obtain ⟨call,data⟩ := h.active.start_iv h.pc h.selected h.kept.valid input offer h.stored ok apart
  refine ⟨call,data,?_⟩
  obtain ⟨pc,live,_,sp,_,_,_,_,_,mem,_⟩ := draw_iv v h.active.live
  have pos : (execute (drawArgs .iv) v).rip = s.rip + 314 := by rw [pc,h.pc,BitVec.add_assoc]; rfl
  have branch : execute (block l (.call .drawIV)) (execute (drawArgs .iv) v) =
      enter l .drawIV s.rip (execute (drawArgs .iv) v) :=
    call_effect l .drawIV s.rip _ live pos ok
  rw [invokeSite,show block l (.args .drawIV) = drawArgs .iv from rfl,branch]
  generalize execute (drawArgs .iv) v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.active.stack,BitVec.sub_sub]; rfl
  have written : Intact s i z := by
    apply h.kept.flag
    rw [mem,show v.regs.get .r12 = _ from h.active.header,show v.regs.get .rax = _ from h.selected,
      byteView_write64,byteView_write64]
    rfl
  apply written.push (back := s.rip + BitVec.ofNat 64 (site .drawIV + 5))
  simp only [enter,st]

end Discv5.OnWhoareyou.X86_64
