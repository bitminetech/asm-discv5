import ImportedProofs.Discv5NodesRecord.X86_64InsertFields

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


variable {v y z : Cpu} {idx : Nat}
    {g : LookupLoad l s} {h : LookupLoad l t}

theorem InsertFields.paired (left : InsertFields l s u q r)
    (right : InsertFields l t v q r) (pc : s.rip = t.rip)
    (ids : (inputAt l (reader s) q).table.localId = (inputAt l (reader t) q).table.localId)
    (same : RowPublic l (reader s) (reader t)) :
    CandidateInsert.X86_64.SamePublic u v := by
  have rows : RowPublic l (reader u) (reader v) :=
    Eq.trans left.keys (Eq.trans same (Eq.symm right.keys))
  refine ⟨by rw [left.pc,right.pc,pc],left.sp.trans right.sp.symm,by rw [left.ret,right.ret,pc],
    left.work.trans right.work.symm,left.self.trans right.self.symm,left.row.trans right.row.symm,
    left.node.trans right.node.symm,?_,?_,?_,?_,?_⟩
  · rw [left.self,right.self,peer_identifier,peer_identifier,left.localNode,right.localNode,ids]
  · rw [left.row,right.row,peer_identifier,peer_identifier]
    exact rows.target
  · rw [left.node,right.node,peer_identifier,peer_identifier,left.incoming,right.incoming]
  · simp only [CandidateInsert.X86_64.count,CandidateInsert.X86_64.countAddress,left.row,right.row]
    exact rows.count
  · intro i hi
    rw [CandidateInsert.X86_64.count,CandidateInsert.X86_64.countAddress,left.row] at hi
    simp only [CandidateInsert.X86_64.slot,left.row,right.row,peer_identifier]
    exact rows.slot i hi

theorem RecordRun.insert_trace {ea eb : EmitFound.X86_64.Transcript} {ia ib : List CandidateInsert.X86_64.Access}
    (valid : l.Valid) (hd : HeaderEntry l s) (hd' : HeaderEntry l t) (pc : s.rip = t.rip) (slot : l.lookupIndex = some idx)
    (initial : Initial l (reader s) q) (other : Initial l (reader t) q)
    (ids : (inputAt l (reader s) q).table.localId = (inputAt l (reader t) q).table.localId)
    (same : RowPublic l (reader s) (reader t))
    (fa : Unchanged l (reader u) (reader s)) (fb : Unchanged l (reader v) (reader t))
    (a : RecordRun d r g u y ea ia) (b : RecordRun d r h v z eb ib) : ia = ib := by
  obtain ⟨_,entryA,da,left⟩ := a.insert_fields valid hd slot initial fa
  obtain ⟨_,entryB,db,right⟩ := b.insert_fields valid hd' slot other fb
  have pair := X86_64.discv5_candidate_insert.equal.publicTrace
  simp only [CandidateInsert.X86_64.requirements] at pair
  exact pair _ _ _ _ _ _ _ _ entryA entryB (left.paired right pc ids same) da db

end Discv5.NodesRecord.X86_64
