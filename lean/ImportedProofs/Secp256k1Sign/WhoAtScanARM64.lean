import ImportedProofs.Secp256k1Sign.WhoResendTraceARM64
import ImportedProofs.Secp256k1Sign.WhoRejectARM64
import ImportedProofs.Secp256k1Sign.WhoScanARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}

open Discv5.SendPacket.ARM64 (Transcript)
open Discv5.Copy.ARM64
variable {x y : State} {tr : Transcript}


open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents)
open Discv5.RecordBuild.ARM64 (Returned)
open Discv5.RecordChange.ARM64 (finish_frame leave_events frame_slots)

variable {code : Crypto.Baseline.Address → Prop}

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference PacketEncode.reference

structure AtScan (l : LinkLayout) (s : State) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (u v : State) : Prop where
  call : ResendCall l s i idx.val v
  sealed : Sealed i keys out u.mem
  post : Posted i idx keys out u.mem v.mem
  saved : SavedBytes s v

theorem NonceStart.advance {xs} (h : NonceStart l s i idx keys out u)
    (g : RequestDispatch.Space i.layout i.send code)
    (arch : i.layout.isa = .arm64) (top : i.layout.childSP = s.sp - 96)
    (input : i.Valid) (w : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (entry : Entry u) (run : Completed u v xs)
    (access : StampAccess v) :
    AtScan l s i idx keys out u (invokeSite l .resend v) := by
  obtain ⟨call,post⟩ := h.call.post g input w counts h.data h.queue entry run access.access0 access.access1 access.access2
  exact ⟨call,h.data,post,h.save g arch top entry run access.access0 access.access1 access.access2⟩

structure Sent (l : LinkLayout) (s : State) (i : Input) (code : Crypto.Baseline.Address → Prop) (t : State) : Prop where
  position : t.pc = s.pc + 556
  branch : route i = .packet (older i) true
  correct : Correct i code (runDecoded (block l .exit) t).mem
  abi : Returned s (runDecoded (block l .exit) t)
  trace : decodedEvents (block l .exit) t =
    frameReturnEvents (s.pc + 556) (s.sp - 96) 96 (s.readReg64 .lr)


theorem AtScan.finish (h : AtScan l s i idx keys out u v)
    (w : waiting i = some idx.val) (key : publicKey (ephemeral i) = some pt)
    (derived : DeriveKeys.reference (derivation i idx.val) = some keys)
    (sign : IDSign.reference (signing i pt) = .ok sig)
    (enc : PacketEncode.reference (packet i idx.val pt keys sig) = .ok out)
    (scan : CompletedScan (forResend i) idx keys out code v.mem t.mem)
    (result : RequestsResend.ARM64.ResultState (forResend i).layout (forwarded i keys out) idx code v t)
    (loan : ∀ b < 96, code (s.sp - 96 + BitVec.ofNat 64 b))
    (aligned : t.spAligned = true)
    (readable : ∀ i : Fin 12, t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Sent l s i code t := by
  have ip := result.abi.pc.trans h.call.back
  have saved : SavedBytes s t := by
    intro b hb
    have same := scan.text _ (loan b hb)
    exact same.trans (h.saved b hb)
  have live := result.abi.running
  have top := result.abi.sp.trans h.call.stack
  obtain ⟨abi,mem⟩ := finish_frame saved top live (by simpa [State.spAligned] using aligned) readable
  refine ⟨ip,(successful w key derived sign enc).1,?_,abi,?_⟩
  · rw [exit_decoded,mem]
    exact scan.correct w key derived sign enc h.sealed h.post
  · have link : t.mem.read64 (t.sp + 8) = s.readReg64 .lr := frame_slots saved top 1
    rw [exit_decoded,leave_events _ aligned readable,link,ip,top]

end Discv5.OnWhoareyou.ARM64
