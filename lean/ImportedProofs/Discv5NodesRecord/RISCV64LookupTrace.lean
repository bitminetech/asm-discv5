import ImportedProofs.Discv5NodesRecord.RISCV64InsertTrace

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : Machine} {w : WriteLoad d p base s} {w' : WriteLoad d p base t}

/-- The row discriminator, compared IDs and queue occupancy determine the
    lookup branch and every child trace, including failed reservations. -/
theorem Selection.trace {ha hb : LookupHistory}
    (valid : l.Valid)
    (initial : Initial l (reader p s) q) (other : Initial l (reader p t) q)
    (ids : (inputAt l (reader p s) q).table.localId = (inputAt l (reader p t) q).table.localId)
    (rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader p s) (reader p t))
    (used : usedAt l (reader p s) = usedAt l (reader p t))
    (a : Selection r w u ha y) (b : Selection r w' v hb z) : ha = hb := by
  obtain ⟨_,_,fa,la⟩ := a
  obtain ⟨_,_,fb,lb⟩ := b
  cases la with
  | absent slot =>
    cases lb with
    | absent => rfl
    | known otherSlot => rw [slot] at otherSlot; contradiction
    | fresh otherSlot => rw [slot] at otherSlot; contradiction
  | known slot ca left next seen =>
    have same := rows _ slot
    cases lb with
    | absent otherSlot => rw [slot] at otherSlot; contradiction
    | known _ cb right =>
      exact congrArg LookupHistory.known (SearchRun.trace valid slot initial other same fa fb ca cb left right)
    | fresh _ _ right peer unseen =>
      have eq := (same.before valid slot initial other left.stable.1 right.stable.1).seen next.peer peer.peer
      rw [seen,unseen] at eq
      contradiction
  | fresh slot ca left peer unseen recorded =>
    have same := rows _ slot
    cases lb with
    | absent otherSlot => rw [slot] at otherSlot; contradiction
    | known _ _ right next seen =>
      have eq := (same.before valid slot initial other left.stable.1 right.stable.1).seen peer.peer next.peer
      rw [unseen,seen] at eq
      contradiction
    | fresh _ cb right peer' _ recorded' =>
      have find := SearchRun.trace valid slot initial other same fa fb ca cb left right
      have emit := RecordRun.emit_trace used peer peer' recorded recorded'
      have insert := RecordRun.insert_trace valid slot initial other ids same
        left.stable.1 right.stable.1 recorded recorded'
      rw [find,emit,insert]

end Discv5.NodesRecord.RISCV64
