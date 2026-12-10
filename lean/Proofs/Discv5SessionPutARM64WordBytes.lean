import Proofs.Discv5SessionPutARM64KeyReadback
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem word_bytes_read64 (m : Memory) (a : Address) :
    Discv5.Bucket.ARM64.wordBytes (m.read64 a) = Discv5.Copy.ARM64.readBytes m a 8 := by
  simp only [Discv5.Bucket.ARM64.wordBytes, Memory.read64, Discv5.Copy.ARM64.readBytes]
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, List.cons.injEq]
  simp
  generalize h0 : m.read8 a = b0
  generalize h1 : m.read8 (a+1#64) = b1
  generalize h2 : m.read8 (a+2#64) = b2
  generalize h3 : m.read8 (a+3#64) = b3
  generalize h4 : m.read8 (a+4#64) = b4
  generalize h5 : m.read8 (a+5#64) = b5
  generalize h6 : m.read8 (a+6#64) = b6
  generalize h7 : m.read8 (a+7#64) = b7
  bv_decide

theorem equal_word_bytes {m n : Memory} {a b : Address} (h : m.read64 a = n.read64 b) :
    Discv5.Copy.ARM64.readBytes m a 8 = Discv5.Copy.ARM64.readBytes n b 8 := by
  rw [←word_bytes_read64, ←word_bytes_read64, h]
end Discv5.SessionPut.ARM64
