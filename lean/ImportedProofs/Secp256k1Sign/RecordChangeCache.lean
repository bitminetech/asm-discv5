import ImportedProofs.Secp256k1Sign.RecordChangeCommit
import Proofs.Discv5BucketARM64Memory

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.Bucket.ARM64 (packed_wordBytes)
open Arm64 (Memory)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
attribute [local irreducible] RecordBuild.reference signRecord build

variable {before current : StateBytes} {x : Input} {ws : List EntrySet.Entry}
    {sk : Vector UInt8 32} {bs : ByteArray} {m : Memory} {base : Address}

structure Cached (current : StateBytes) (bs : ByteArray) : Prop where
  small : bs.size ≤ 300
  length : ∀ i : Fin 8, current (184 + i.val) =
    (BitVec.ofNat 64 bs.size).extractLsb' (8*i.val) 8
  data : ∀ i : Fin bs.size, current (192 + i.val) = bs[i.val].toBitVec

theorem cached (committed : wire x ws sk = some bs)
    (post : Same current (state before x ws sk)) (small : bs.size ≤ 300) :
    Cached current bs := by
  simp only [state,committed] at post
  refine ⟨small,fun i => ?_,fun i => ?_⟩
  · rw [post _ (by omega),record_length]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show bs.size < 2^64 by omega)]
  · rw [post _ (by omega),record_byte]

theorem Cached.word (h : Cached (stateAt m base) bs) :
    m.read64 (base + 184) = BitVec.ofNat 64 bs.size := by
  have b (i : Fin 8) : m.read8 (base + 184 + BitVec.ofNat 64 i.val) =
      (BitVec.ofNat 64 bs.size).extractLsb' (8*i.val) 8 := by
    simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using h.length i
  unfold Arm64.Memory.read64
  rw [b ⟨0,by decide⟩, b ⟨1,by decide⟩, b ⟨2,by decide⟩, b ⟨3,by decide⟩,
      b ⟨4,by decide⟩, b ⟨5,by decide⟩, b ⟨6,by decide⟩, b ⟨7,by decide⟩]
  exact packed_wordBytes _

theorem Cached.byte (h : Cached (stateAt m base) bs) (i : Nat) (hi : i < bs.size) :
    m.read8 (base + 192 + BitVec.ofNat 64 i) = bs[i]!.toBitVec := by
  simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc,getElem!_pos bs i hi] using h.data ⟨i,hi⟩

theorem Cached.size (h : Cached current bs) : (BitVec.ofNat 64 bs.size).toNat = bs.size := by
  have := h.small
  exact Nat.mod_eq_of_lt (by omega)

end Discv5.RecordBuild.Change
