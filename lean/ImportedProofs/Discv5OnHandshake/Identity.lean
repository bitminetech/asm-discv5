import ImportedProofs.Discv5OnHandshake.Record
import ImportedProofs.Discv5OnHandshake.PutAreas
import Proofs.Discv5OnAddNodePublication

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout Within SameField offset_within)
open SendMessage.Layout (atOffset)
open ENRDecode (CheckedRecord)

variable {l : Layout} {d : SendMessage.Input} {r : CheckedRecord} {i : Input} {m n : Memory}

def identityBit (i : Input) (r : CheckedRecord) :=
  Reference.byteEqual (bytes r.nodeId) (bytes i.sender) 32

theorem identity_zero : identityBit i r = 0 ↔ r.nodeId ≠ i.sender := by
  rw [ne_eq,← compared r i]
  unfold identityBit Reference.byteEqual
  split <;> decide

theorem identity_area (v : l.Valid d) : Within (atOffset l.scratch 2264 32) l.scratch := by
  have room := v.room
  exact offset_within v.scratch.1 (by omega) (by decide)

structure IdPair (l : Layout) (i : Input) (r : CheckedRecord) (m : Memory) : Prop where
  decoded : SameField (field m (l.scratch.base + 2264)) (bytes r.nodeId)
  claimed : SameField (field m (l.scratch.base + 176)) (bytes i.sender)

theorem IdPair.published (record : OnAddNode.Published (field m (l.scratch.base+2264)) r)
    (cache : Cache l i m) : IdPair l i r m := by
  refine ⟨?_,cache.sender⟩
  intro j hj
  have h := record.id j (by simpa using hj)
  simpa [bytes,hj] using h

theorem IdPair.advance (v : l.Valid d) (pair : IdPair l i r m)
    (step : OnMessagePacket.Intact l m n) : IdPair l i r n :=
  ⟨fun j hj => (step _ (.inl (put_inside (identity_area v) j hj))).trans (pair.decoded j hj),
   fun j hj => (step _ (.inl (put_inside (put_areas v).id j hj))).trans (pair.claimed j hj)⟩

theorem IdPair.compare (pair : IdPair l i r m) :
    Reference.byteEqual (field m (l.scratch.base+2264)) (field m (l.scratch.base+176)) 32 =
      identityBit i r := by
  unfold identityBit Reference.byteEqual
  apply if_congr _ rfl rfl
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨fun h j hj => (pair.decoded j hj).symm.trans ((h j hj).trans (pair.claimed j hj)),
    fun h j hj => (pair.decoded j hj).trans ((h j hj).trans (pair.claimed j hj).symm)⟩

end Discv5.OnHandshake
