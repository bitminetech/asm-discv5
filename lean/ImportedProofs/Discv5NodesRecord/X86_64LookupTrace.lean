import ImportedProofs.Discv5NodesRecord.X86_64InsertTrace

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : Cpu} {w : WriteLoad d s} {w' : WriteLoad d t}

/-- The row discriminator, compared IDs and queue occupancy determine the
    lookup branch and every child trace, including failed reservations. -/
theorem Selection.trace {ha hb : LookupHistory}
    (valid : l.Valid) (hd : HeaderEntry l s) (hd' : HeaderEntry l t) (pc : s.rip = t.rip)
    (initial : Initial l (reader s) q) (other : Initial l (reader t) q)
    (ids : (inputAt l (reader s) q).table.localId = (inputAt l (reader t) q).table.localId)
    (rows : ∀ i, l.lookupIndex = some i → RowPublic l (reader s) (reader t))
    (used : usedAt l (reader s) = usedAt l (reader t))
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
      exact congrArg LookupHistory.known (SearchRun.trace valid hd hd' pc slot initial other same fa fb ca cb left right)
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
      have find := SearchRun.trace valid hd hd' pc slot initial other same fa fb ca cb left right
      have emit := RecordRun.emit_trace valid hd hd' pc used peer peer' recorded recorded'
      have insert := RecordRun.insert_trace valid hd hd' pc slot initial other ids same
        left.stable.1 right.stable.1 recorded recorded'
      rw [find,emit,insert]

end Discv5.NodesRecord.X86_64
