import ImportedProofs.Secp256k1Sign.WhoSendStack
import ImportedProofs.Secp256k1Sign.WhoSendSameX86_64
import ImportedProofs.Secp256k1Sign.WhoSentX86_64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairX86_64
import ImportedProofs.Secp256k1Sign.WhoSealedX86_64
import ImportedProofs.Secp256k1Sign.WhoPublishX86_64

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


open Crypto.Baseline (Region)
open Discv5.SendPacket.X86_64 (LocalWrite stack actionStack)
open SendMessage (queue_used_region)
open Crypto.HMACSHA256.X86_64 (savedBase)

theorem SendCall.save (h : SendCall l s i idx.val u)
    (valid : i.layout.Valid i.send)
    (arch : i.layout.isa = .x86_64) (top : i.layout.childSP = s.regs.rsp - 64)
    (q : QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire)
    (data : Sealed i keys out (byteView u.mem)) (old : RecordBuild.X86_64.Saved s u)
    (result : SendPacket.X86_64.Result u v i.send.destination i.send.padding out.wire) :
    RecordBuild.X86_64.Saved s v := by
  intro b hb
  apply Eq.trans _ (old b hb)
  let a := savedBase s + BitVec.ofNat 64 b
  have away : ¬LocalWrite u a := by
    rintro (hit|hit)
    · change (Region.mk (u.regs.rsp - 64) 64).Contains (savedBase s + BitVec.ofNat 64 b) at hit
      rw [h.stack] at hit
      have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
        change s.regs.rsp - 48#64 + _ = _
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr] at hit
      exact below_saved (s.regs.rsp - 64) 64 (16+b) (by omega) hit
    · change (Region.mk (u.regs.rsp - 128) 64).Contains (savedBase s + BitVec.ofNat 64 b) at hit
      rw [h.stack] at hit
      have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 - 64 + BitVec.ofNat 64 (80+b) := by
        change s.regs.rsp - 48#64 + _ = _
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr] at hit
      rw [show s.regs.rsp - 64 - 128 = s.regs.rsp - 64 - 64 - 64 by bv_omega] at hit
      exact below_saved (s.regs.rsp - 64 - 64) 64 (80+b) (by omega) hit
  have owns : i.layout.own = 72 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 8 := by rw [SendMessage.Layout.linkBytes,arch];rfl
  have addr : i.layout.childSP + BitVec.ofNat 64 (16+b) = a := by
    rw [top,BitVec.ofNat_add]
    change _ = s.regs.rsp - 48#64 + _
    bv_omega
  have free : ¬i.layout.actions.Contains a := by
    exact fun action => valid.stackActions a ⟨addr ▸ child_stack valid (16+b) (by omega) (by omega),action⟩
  unfold SendPacket.X86_64.Result at result
  rw [q.capacity,q.used,← enqueue] at result
  by_cases room : sendLength out.wire ≤ i.send.capacity - 24 - i.send.used
  · rw [queue_fits room] at result
    obtain ⟨record,used⟩ := queue_regions q
    apply result.2 a away
    · rw [record]
      exact fun bad => free ((queue_record_region valid data.packet room).2.1.2 a bad)
    · rw [used]
      exact fun bad => free ((queue_used_region valid).2.2 a bad)
  · rw [queue_short (wire := out.wire) (i := i.send) (Nat.lt_of_not_le room)] at result
    exact result a away

end Discv5.OnWhoareyou.X86_64
