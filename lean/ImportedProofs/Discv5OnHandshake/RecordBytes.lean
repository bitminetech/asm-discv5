import ImportedProofs.Discv5OnHandshake.RecordAreas
import Proofs.Discv5OnAddNodeARM64Readback

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout)
open OnAddNode (word64 word_at)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure EmbeddedAt (l : Layout) (i : Input) (m : Memory) : Prop where
  capacity : word64 (field m (embedded l).base) 0 = 324
  offset : word64 (field m (embedded l).base) 8 = 24
  count : word64 (field m (embedded l).base) 16 = BitVec.ofNat 64 i.record.size
  payload : ∀ j : Fin i.record.size, field m (embedded l).base (24 + j.val) = i.record[j.val].toBitVec

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n : Memory}

theorem EmbeddedAt.preserve (v : l.Valid d) (dec : Decoded i) (h : EmbeddedAt l i m)
    (e : ∀ a, (embedded l).Contains a → n.read8 a = m.read8 a) : EmbeddedAt l i n := by
  have same (j : Nat) (hj : j < 324) :
      field n (embedded l).base j = field m (embedded l).base j :=
    e _ (caller_region_contains_offset _ (record_areas v 0 (by decide)).record.1 j hj)
  have header (k : Nat) (hk : k ≤ 16) :
      word64 (field n (embedded l).base) k = word64 (field m (embedded l).base) k := by
    unfold word64
    simp only [same (k+7) (by omega),same (k+6) (by omega),same (k+5) (by omega),
      same (k+4) (by omega),same (k+3) (by omega),same (k+2) (by omega),
      same (k+1) (by omega),same (k+0) (by omega)]
  have size := dec.record_size.2
  exact ⟨(header 0 (by decide)).trans h.capacity,(header 8 (by decide)).trans h.offset,
    (header 16 (by decide)).trans h.count,fun j => (same _ (by omega)).trans (h.payload j)⟩

theorem EmbeddedAt.byteList (v : l.Valid d) (dec : Decoded i) (h : EmbeddedAt l i m) :
    Rlp.Layout.ByteListAt m.read8 (embedded l) 24 i.record := by
  have regions := record_areas v 0 (by decide)
  have small := dec.record_size.2
  refine ⟨⟨⟨regions.record.1,regions.align.1,by change 8 ≤ 324; decide,
    word_at (start := 0) (n := 324) h.capacity (by decide)⟩,by decide,by decide,?_,
    word_at (start := 8) (n := 24) h.offset (by decide),word_at h.count (by omega)⟩,h.payload⟩
  change 24 + 1*i.record.size ≤ 324
  omega

theorem EmbeddedAt.length (h : EmbeddedAt l i m) :
    m.read64 (l.scratch.base + 352) = BitVec.ofNat 64 i.record.size := by
  have a := OnAddNode.ARM64.load64 m (embedded l).base 16
  change m.read64 (l.scratch.base + 336#64 + 16#64) = _ at a
  rw [BitVec.add_assoc] at a
  exact a.trans h.count

theorem arena_head (v : l.Valid d) {k : Nat} (hk : k < 8) :
    (arena l).Contains ((arena l).base + BitVec.ofNat 64 k) :=
  caller_region_contains_offset _ (record_areas v 0 (by decide)).scratch.1 k
    (by change k < 10240; omega)

end Discv5.OnHandshake
