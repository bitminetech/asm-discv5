import ImportedProofs.Discv5SendMessage.Arguments
import ImportedProofs.Discv5PacketEncode.Result

namespace Discv5.SendMessage
open Crypto.Baseline (Address)
open Arm64 (Memory)
open PacketEncode (Bytes Arguments)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 8000

variable {l : Layout} {i : Input} {m n : Memory} {code count : Word} {text : Address → Prop}

abbrev EncoderResult (l : Layout) (i : Input) (count : Word) (text : Address → Prop)
    (m n : Memory) (code : Address) :=
  PacketEncode.Result (l.encoder (selected i) count) l.frame (packet i (material i)) text m n code

theorem encoder_expected (l : Layout) (i : Input) (count : Word) :
    (l.encoder (selected i) count).expected (packet i (material i)) =
      PacketEncode.reference (packet i (material i)) := by
  apply if_neg
  intro h
  exact (by decide : (0 : UInt64) ≠ 2) h.1

theorem returned_nonce (before : ReadyBody m l i) (run : EncoderResult l i count text m n code) :
    Bytes n l.nonce.base (reference i).nonce.toList := by
  rw [← nonce_address]
  have data := before.nonce
  rw [← nonce_address] at data
  exact run.unchanged.bytes 16 (by change 16 + (material i).nonce.toList.length ≤ 528; simp) data

theorem encode_status (run : EncoderResult l i count text m n code) :
    code = if (material i).message.size ≤ 1193 then 0 else 6 := by
  have h := run.reference
  rw [encoder_expected] at h
  split
  · next fit =>
    rw [(encoded i _ fit).1] at h
    exact h
  · next large =>
    rw [oversize i _ (Nat.lt_of_not_le large)] at h
    exact h

theorem no_enqueue (run : EncoderResult l i count text m n code) (failed : code ≠ 0) :
    code = 6 ∧ (reference i).send = none ∧ PacketEncode.SameBytes m n l.output := by
  have large : 1193 < (material i).message.size := by
    apply Nat.lt_of_not_le
    exact fun fit => failed ((encode_status run).trans (if_pos fit))
  exact ⟨(encode_status run).trans (if_neg (Nat.not_le_of_lt large)),
    not_queued i large,(run.failure failed).2⟩

structure PacketReady (n : Memory) (l : Layout) (i : Input) : Prop where
  fits : (material i).message.size ≤ 1193
  length : (wire i (material i)).size = 87 + (material i).message.size
  limit : (wire i (material i)).size ≤ 1280
  output : EncodedByteList n l.output.base ⟨1304,24,wire i (material i)⟩
  send : (reference i).send = SendPacket.reference i.capacity i.used i.destination i.padding
    (wire i (material i))

theorem enqueue_input (run : EncoderResult l i count text m n code) (ok : code = 0) :
    PacketReady n l i := by
  have fit : (material i).message.size ≤ 1193 := by
    by_contra large
    exact (by decide : (0 : Address) ≠ 6)
      (ok.symm.trans ((encode_status run).trans (if_neg large)))
  obtain ⟨a,auth,_,_,_,limit,out⟩ := run.success ok
  rw [prepare_message i _ fit] at auth
  cases auth
  exact ⟨fit,(encoded i _ fit).2,limit,out.wire,queue_result i fit⟩

theorem packet_readback (ok : PacketReady n l i) :
    n.read64 (l.output.base + 16) = BitVec.ofNat 64 (wire i (material i)).size ∧
    Bytes n (l.output.base+24) (wire i (material i)).data.toList :=
  ⟨ok.output.count,Bytes.of_list (v := ⟨1304,24,wire i (material i)⟩) ok.output⟩

end Discv5.SendMessage
