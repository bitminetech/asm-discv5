import ImportedProofs.Discv5PacketEncode.Updates
import Proofs.Discv5PacketEncodeARM64Lists

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

open Arm64
open Discv5.Bucket.ARM64 (read64_write64 write64_outside)

theorem header_store (m : Memory) (b v : Address) (j : Nat) (slot : j < 3) :
    HeaderStore m (m.write64 (b + BitVec.ofNat 64 (8*j)) v) b j v := by
  apply HeaderStore.of_bytes slot
  · exact read64_write64 _ _ _
  · intro k _ a _ diff
    unfold Memory.read8
    rw [write64_outside]
    rintro ⟨c,hc,eq⟩
    exact diff c hc eq

theorem init_words (m : Memory) (b : Address) (cap n : Nat) :
    Descriptor
      (((m.write64 (b + 16#64) (BitVec.ofNat 64 n)).write64 b (BitVec.ofNat 64 cap)).write64 (b + 8#64) 24#64)
      b cap n := by
  have first := header_store m b (BitVec.ofNat 64 n) 2 (by decide)
  have second := header_store (m.write64 (b + 16#64) (BitVec.ofNat 64 n)) b
    (BitVec.ofNat 64 cap) 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at second
  exact initial_descriptor first second (header_store _ b 24#64 1 (by decide))

theorem publish_words (m : Memory) (b : Address) (cap n : Nat)
    (size : m.read64 b = BitVec.ofNat 64 cap) :
    Descriptor ((m.write64 (b + 8#64) 24#64).write64 (b + 16#64) (BitVec.ofNat 64 n)) b cap n := by
  exact packet_descriptor size (header_store _ b 24#64 1 (by decide))
    (header_store _ b _ 2 (by decide))

end Discv5.PacketEncode.ARM64
