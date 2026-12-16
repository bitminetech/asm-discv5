import ImportedProofs.Discv5NodesRecord.ARM64InsertFields

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : State} {idx : Nat}
    {g : LookupLoad l s} {h : LookupLoad l t}

theorem InsertFields.paired (left : InsertFields l s u q r)
    (right : InsertFields l t v q r) (pc : s.pc = t.pc)
    (ids : (inputAt l (reader s) q).table.localId = (inputAt l (reader t) q).table.localId)
    (same : RowPublic l (reader s) (reader t)) :
    CandidateInsert.ARM64.SamePublic u v := by
  have rows : RowPublic l (reader u) (reader v) :=
    Eq.trans left.keys (Eq.trans same (Eq.symm right.keys))
  refine ⟨by rw [left.pc,right.pc,pc],left.sp.trans right.sp.symm,by rw [left.ret,right.ret,pc],
    left.work.trans right.work.symm,left.row.trans right.row.symm,left.node.trans right.node.symm,
    left.self.trans right.self.symm,?_,?_,?_,?_,?_⟩
  · rw [left.self,right.self,peer_identifier,peer_identifier,left.localNode,right.localNode,ids]
  · rw [left.row,right.row,peer_identifier,peer_identifier]
    exact rows.target
  · rw [left.node,right.node,peer_identifier,peer_identifier,left.incoming,right.incoming]
  · simp only [CandidateInsert.ARM64.count,CandidateInsert.ARM64.countAddress,left.row,right.row]
    exact rows.count
  · intro i hi
    rw [CandidateInsert.ARM64.count,CandidateInsert.ARM64.countAddress,left.row] at hi
    simp only [CandidateInsert.ARM64.slot,left.row,right.row,peer_identifier]
    exact rows.slot i hi

theorem RecordRun.insert_trace {ea eb : EmitFound.ARM64.Transcript} {ia ib : List CandidateInsert.ARM64.Access}
    (valid : l.Valid) (pc : s.pc = t.pc) (slot : l.lookupIndex = some idx)
    (initial : Initial l (reader s) q) (other : Initial l (reader t) q)
    (ids : (inputAt l (reader s) q).table.localId = (inputAt l (reader t) q).table.localId)
    (same : RowPublic l (reader s) (reader t))
    (fa : Unchanged l (reader u) (reader s)) (fb : Unchanged l (reader v) (reader t))
    (a : RecordRun d r g u y ea ia) (b : RecordRun d r h v z eb ib) : ia = ib := by
  obtain ⟨_,entryA,da,left⟩ := a.insert_fields valid slot initial fa
  obtain ⟨_,entryB,db,right⟩ := b.insert_fields valid slot other fb
  have pair := ARM64.discv5_candidate_insert.equal.publicTrace
  simp only [CandidateInsert.ARM64.requirements] at pair
  exact pair _ _ _ _ _ _ entryA entryB (left.paired right pc ids same) da db

end Discv5.NodesRecord.ARM64
