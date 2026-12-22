import ImportedProofs.Secp256k1Sign.WhoResendTraceX86_64
import ImportedProofs.Secp256k1Sign.WhoRejectX86_64
import ImportedProofs.Secp256k1Sign.WhoScanX86_64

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

open Discv5.SendPacket.X86_64 (Transcript)
open Discv5.Copy.X86_64
variable {x y : Cpu} {tr : Transcript}


open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.RecordChange.X86_64 (finish_frame leave_view)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

variable {code : Crypto.Baseline.Address → Prop}

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference PacketEncode.reference

structure AtScan (l : LinkLayout) (s : Cpu) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (u v : Cpu) : Prop where
  call : ResendCall l s i idx.val v
  sealed : Sealed i keys out (byteView u.mem)
  post : Posted i idx keys out (byteView u.mem) (byteView v.mem)
  saved : RecordBuild.X86_64.Saved s v

theorem NonceStart.advance {auth xs} (h : NonceStart l s i idx keys out u)
    (g : RequestDispatch.Space i.layout i.send code)
    (arch : i.layout.isa = .x86_64) (top : i.layout.childSP = s.regs.rsp - 64)
    (input : i.Valid) (w : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (entry : Entry auth u) (run : Completed u v xs)
    (ok : canonical (target l s.rip .resend) = true) (apart : PushSafe s i) :
    AtScan l s i idx keys out u (invokeSite l .resend v) := by
  obtain ⟨call,post⟩ := h.call.post g input w counts h.data h.queue entry run ok apart
  exact ⟨call,h.data,post,h.save g arch top entry run ok⟩

structure Sent (l : LinkLayout) (s : Cpu) (i : Input) (code : Crypto.Baseline.Address → Prop) (t : Cpu) : Prop where
  position : t.rip = s.rip + 593
  branch : route i = .packet (older i) true
  correct : Correct i code (byteView (execute (block l .exit) t).mem)
  abi : Returned s t (execute (block l .exit) t)
  trace : parentTrace (block l .exit) t = badExit s


theorem AtScan.finish (h : AtScan l s i idx keys out u v)
    (w : waiting i = some idx.val) (key : publicKey (ephemeral i) = some pt)
    (derived : DeriveKeys.reference (derivation i idx.val) = some keys)
    (sign : IDSign.reference (signing i pt) = .ok sig)
    (enc : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out)
    (scan : CompletedScan (forResend i) idx keys out code (byteView v.mem) (byteView t.mem))
    (result : RequestsResend.X86_64.ResultState (forResend i).layout (forwarded i keys out) idx code v t)
    (loan : ∀ b < 56, code (savedBase s + BitVec.ofNat 64 b))
    (start : s.ms = none) (ret : canonical (returnPC s) = true) :
    Sent l s i code t := by
  have ip := result.abi.pc.trans h.call.back
  have saved : RecordBuild.X86_64.Saved s t := by
    intro b hb
    have same := scan.text _ (loan b hb)
    rw [byteView_read,byteView_read] at same
    exact same.trans (h.saved b hb)
  have live := result.abi.running
  have top : t.regs.rsp = s.regs.rsp - 56 := by
    rw [result.abi.sp,h.call.stack]
    bv_omega
  obtain ⟨abi,mem⟩ := finish_frame saved start live ret top
  refine ⟨ip,(successful w key derived sign enc).1,?_,abi,?_⟩
  · rw [exit_decoded,mem]
    exact scan.correct w key derived sign enc h.sealed h.post
  · rw [exit_decoded,leave_view t live,ip,top]
    rfl

end Discv5.OnWhoareyou.X86_64
