import ImportedProofs.Secp256k1Sign.WhoSendStack
import ImportedProofs.Secp256k1Sign.WhoSendSameARM64
import ImportedProofs.Secp256k1Sign.WhoSentARM64
import ImportedProofs.Secp256k1Sign.WhoEncoderPairARM64
import ImportedProofs.Secp256k1Sign.WhoSealedARM64
import ImportedProofs.Secp256k1Sign.WhoPublishARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}



open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {idx : Fin 32} {out other : PacketEncode.Output}


open Crypto.Baseline (Region)
open Discv5.SendPacket.ARM64 (LocalWrite stack actionStack)
open SendMessage (queue_used_region)


theorem SendCall.save (h : SendCall l s i idx.val u)
    (valid : i.layout.Valid i.send)
    (arch : i.layout.isa = .arm64) (top : i.layout.childSP = s.sp - 96)
    (q : QueueArgs u (RequestDispatch.selectSlot i.layout idx) i.send out.wire)
    (data : Sealed i keys out u.mem) (old : SavedBytes s u)
    (result : SendPacket.ARM64.Result u v i.send.destination i.send.padding out.wire) :
    SavedBytes s v := by
  intro b hb
  apply Eq.trans _ (old b hb)
  let a := s.sp - 96 + BitVec.ofNat 64 b
  have away : ¬LocalWrite u a := by
    rintro (hit|hit)
    · change (Region.mk (u.sp - 96) 96).Contains (s.sp - 96 + BitVec.ofNat 64 b) at hit
      rw [h.stack] at hit
      exact below_saved (s.sp - 96) 96 b (by omega) hit
    · change (Region.mk (u.sp - 192) 96).Contains (s.sp - 96 + BitVec.ofNat 64 b) at hit
      rw [h.stack] at hit
      have addr : s.sp - 96 + BitVec.ofNat 64 b = s.sp - 96 - 96 + BitVec.ofNat 64 (96+b) := by
        rw [BitVec.ofNat_add]
        bv_omega
      rw [addr] at hit
      rw [show s.sp - 96 - 192 = s.sp - 96 - 96 - 96 by bv_omega] at hit
      exact below_saved (s.sp - 96 - 96) 96 (96+b) (by omega) hit
  have owns : i.layout.own = 96 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 0 := by rw [SendMessage.Layout.linkBytes,arch];rfl
  have addr : i.layout.childSP + BitVec.ofNat 64 b = a := by
    rw [top]
  have free : ¬i.layout.actions.Contains a := by
    exact fun action => valid.stackActions a ⟨addr ▸ child_stack valid b (by omega) (by omega),action⟩
  unfold SendPacket.ARM64.Result at result
  rw [q.capacity,q.used,← enqueue] at result
  apply Crypto.ARM64.Imported.read8_of_cell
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

end Discv5.OnWhoareyou.ARM64
