import ImportedProofs.Discv5NodesRecord.RISCV64InsertFields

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


variable {v y z : Machine} {idx : Nat}
    {g : LookupLoad l p base s} {h : LookupLoad l p base t}

theorem InsertFields.paired (left : InsertFields l p base s u q r)
    (right : InsertFields l p base t v q r)
    (ids : (inputAt l (reader p s) q).table.localId = (inputAt l (reader p t) q).table.localId)
    (same : RowPublic l (reader p s) (reader p t)) :
    CandidateInsert.RISCV64.SamePublic p p u v := by
  have rows : RowPublic l (reader p u) (reader p v) :=
    Eq.trans left.keys (Eq.trans same (Eq.symm right.keys))
  refine ⟨left.ret.trans right.ret.symm,left.sp.trans right.sp.symm,
    left.work.trans right.work.symm,left.self.trans right.self.symm,left.row.trans right.row.symm,
    left.node.trans right.node.symm,?_,?_,?_,?_,?_⟩
  · rw [left.self,right.self,peer_identifier,peer_identifier,left.localNode,right.localNode,ids]
  · rw [left.row,right.row,peer_identifier,peer_identifier]
    exact rows.target
  · rw [left.node,right.node,peer_identifier,peer_identifier,left.incoming,right.incoming]
  · simp only [CandidateInsert.RISCV64.count,CandidateInsert.RISCV64.countAddress,left.row,right.row]
    exact rows.count
  · intro i hi
    rw [CandidateInsert.RISCV64.count,CandidateInsert.RISCV64.countAddress,left.row] at hi
    simp only [CandidateInsert.RISCV64.slot,left.row,right.row,peer_identifier]
    exact rows.slot i hi

theorem RecordRun.insert_trace {ea eb : EmitFound.RISCV64.Transcript} {ia ib : List CandidateInsert.RISCV64.Access}
    (valid : l.Valid) (slot : l.lookupIndex = some idx)
    (initial : Initial l (reader p s) q) (other : Initial l (reader p t) q)
    (ids : (inputAt l (reader p s) q).table.localId = (inputAt l (reader p t) q).table.localId)
    (same : RowPublic l (reader p s) (reader p t))
    (fa : Unchanged l (reader p u) (reader p s)) (fb : Unchanged l (reader p v) (reader p t))
    (a : RecordRun d r g u y ea ia) (b : RecordRun d r h v z eb ib) : ia = ib := by
  obtain ⟨_,entryA,da,left⟩ := a.insert_fields valid slot initial fa
  obtain ⟨_,entryB,db,right⟩ := b.insert_fields valid slot other fb
  have pair := RISCV64.discv5_candidate_insert.equal.publicTrace
  simp only [CandidateInsert.RISCV64.requirements] at pair
  exact pair _ _ _ _ _ _ _ _ _ entryA entryB (left.paired right ids same) da db

end Discv5.NodesRecord.RISCV64
