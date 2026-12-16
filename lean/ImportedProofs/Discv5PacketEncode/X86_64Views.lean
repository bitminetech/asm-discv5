import Proofs.X86_64.Memory64
import ImportedProofs.Discv5PacketEncode.Updates
import Proofs.Discv5PacketEncodeX86_64Lists

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

theorem header_store (m : Mem) (b v : Address) (j : Nat) (slot : j < 3) :
    HeaderStore (byteView m) (byteView (m.writeSize .q (b + BitVec.ofNat 64 (8*j)) v)) b j v := by
  apply HeaderStore.of_bytes slot
  · rw [← byteView_read64,read_write_word]
  · intro k _ a _ diff
    exact writeN_outside _ _ _ _ 8 diff

theorem init_words (m : Mem) (b : Address) (cap n : Nat) :
    Descriptor
      (byteView (((m.writeSize .q (b + 16#64) (BitVec.ofNat 64 n)).writeSize .q b (BitVec.ofNat 64 cap)).writeSize .q (b + 8#64) 24#64))
      b cap n := by
  have first := header_store m b (BitVec.ofNat 64 n) 2 (by decide)
  have second := header_store (m.writeSize .q (b + 16#64) (BitVec.ofNat 64 n)) b
    (BitVec.ofNat 64 cap) 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at second
  exact initial_descriptor first second (header_store _ b 24#64 1 (by decide))

theorem publish_words (m : Mem) (b : Address) (cap n : Nat)
    (size : (byteView m).read64 b = BitVec.ofNat 64 cap) :
    Descriptor (byteView ((m.writeSize .q (b + 8#64) 24#64).writeSize .q (b + 16#64) (BitVec.ofNat 64 n))) b cap n := by
  exact packet_descriptor size (header_store _ b 24#64 1 (by decide))
    (header_store _ b _ 2 (by decide))

end Discv5.PacketEncode.X86_64
