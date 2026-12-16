import ImportedProofs.Discv5PacketEncode.Windows

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

/-- A call's exact input bytes, length and address bounds, before its link
    instruction executes. The caller retains ownership throughout the copy. -/
structure Payload (m : Arm64.Memory) (input output : Discv5.Baseline.Region)
    (dst src n : Address) (xs : List UInt8) : Prop where
  window : CopyWindow input output dst src n
  count : n.toNat = xs.length
  content : Bytes m src xs

namespace Payload

variable {l : Layout} {i : Input} {a : Authdata} {f : Frame} {m t : Arm64.Memory}
variable {input output : Discv5.Baseline.Region} {dst src n : Address} {xs : List UInt8}

theorem written (h : Payload m input output dst src n xs)
    (copied : ∀ j < n.toNat, t.read8 (dst + BitVec.ofNat 64 j) =
      m.read8 (src + BitVec.ofNat 64 j)) : Bytes t dst xs := by
  rw [h.count] at copied
  exact h.content.transfer copied

theorem field {k : Field} (valid : l.Valid i) (loan : k.Loan l)
    (source : InputBytes m l i) (active : k.active l i) :
    Payload m (nativeRegion l.inputArea) (nativeRegion (k.owner l))
      (k.dst l) (k.src l) k.count (k.bytes i) :=
  ⟨loan.window valid,k.exact_count.trans (k.length i).symm,Field.input source active⟩

theorem record (valid : l.Valid i) (loan : l.RecordLoan i dst src n)
    (source : InputBytes m l i) (active : l.recordUsed i) :
    Payload m (nativeRegion l.inputArea) (nativeRegion l.output)
      dst src n i.record.data.toList := by
  refine ⟨loan.window valid,?_,?_⟩
  · rw [loan.size,Array.length_toList]; rfl
  · rw [loan.source]
    exact (source.record_words active).2.2

theorem literal (valid : l.Valid i) (p : Address)
    (code : Crypto.Baseline.Region.Valid ⟨p,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨p,6⟩ l.output)
    (bytes : Bytes m p [100,105,115,99,118,53]) :
    Payload m ⟨p,6⟩ (nativeRegion l.output) (l.head+568#64) p 6#64 [100,105,115,99,118,53] :=
  ⟨protocol_window valid p code apart,rfl,bytes⟩

theorem segment {k : Segment} (sizes : Buffers l i a) (loan : k.Loan l f i a)
    (source : k.Source m l f i a) :
    Payload m (nativeRegion (k.inputOwner l f)) (nativeRegion (k.outputOwner l f))
      (k.dst l f i a) (k.src l f) (k.count i a) (k.data i a).data.toList := by
  refine ⟨loan.window,?_,?_⟩
  · rw [(Segment.counts sizes).2.2,Array.length_toList]; rfl
  · cases k with
    | plain => exact (ClearBytes.encoded source).2
    | masked => exact Bytes.of_list (v := maskList i a) source
    | sealedBody => exact Bytes.of_list (v := cipherList i a) source

end Payload

end Discv5.PacketEncode
