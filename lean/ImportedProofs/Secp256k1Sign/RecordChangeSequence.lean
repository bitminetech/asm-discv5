import ImportedProofs.Secp256k1Sign.RecordChangeCache
import ImportedProofs.Secp256k1Sign.RecordChangeTransfer

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.Bucket.ARM64 (packed_wordBytes)
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)
open Arm64 (Memory)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {m : Memory} {base : Address} {seq : UInt64} {before current : StateBytes}

theorem Sequence.word (h : Sequence (stateAt m base) seq) :
    m.read64 (base + 104) = seq.toBitVec := by
  have b (i : Fin 8) : m.read8 (base + 104 + BitVec.ofNat 64 i.val) =
      seq.toBitVec.extractLsb' (8*i.val) 8 := by
    simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using h i i.isLt
  unfold Arm64.Memory.read64
  rw [b ⟨0,by decide⟩, b ⟨1,by decide⟩, b ⟨2,by decide⟩, b ⟨3,by decide⟩,
      b ⟨4,by decide⟩, b ⟨5,by decide⟩, b ⟨6,by decide⟩, b ⟨7,by decide⟩]
  exact packed_wordBytes _

theorem Sequence.kept (h : Sequence before seq)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → current i = before i) :
    Sequence current seq := by
  intro j hj
  rw [frame _ (by omega) (by omega),h j hj]

theorem sequence_written (h : Same current (writeSeq seq before)) : Sequence current seq := by
  intro j hj
  rw [h _ (by omega),writeSeq,if_pos (by omega),Nat.add_sub_cancel_left]

theorem store_sequence (m : Memory) (base : Address) (seq : UInt64) :
    Same (stateAt (m.write64 (base + 104) seq.toBitVec) base)
      (writeSeq seq (stateAt m base)) := by
  intro i hi
  rw [writeSeq]
  split
  · let j : Fin 8 := ⟨i-104,by omega⟩
    have place : i = 104 + j.val := by dsimp [j]; omega
    rw [place,stateAt,BitVec.ofNat_add,← BitVec.add_assoc,Nat.add_sub_cancel_left]
    exact write64_byte _ _ _ j
  · apply read8_write64_outside_ne
    intro j eq
    have := direct_unique base i hi (104+j.val) (by omega) (by
      simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
    omega

def adjustWord (up : Bool) (v : Address) := if up then v + 1 else v - 1

theorem adjust_sequence (up : Bool) (h : Sequence (stateAt m base) seq) :
    Same (stateAt (m.write64 (base + 104) (adjustWord up (m.read64 (base + 104)))) base)
      (writeSeq (if up then seq+1 else seq-1) (stateAt m base)) := by
  rw [h.word]
  cases up
  · exact store_sequence m base (seq-1)
  · exact store_sequence m base (seq+1)

end Discv5.RecordBuild.Change
