import Proofs.Discv5NodesRecordPublicRow
import ImportedProofs.Discv5NodesRecord.X86_64StageTrace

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

open Discv5.CandidateFind.X86_64 (lookup needle count slotData request)

private theorem find_fields (valid : l.Valid) (header : HeaderEntry l s)
    (slot : l.lookupIndex = some idx) (initial : Initial l (reader s) q)
    (before : Unchanged l (reader u) (reader s))
    (ready : Buffered d s u r 80) :
    let c := sendFind l s.rip u
    c.rip = childPC s.rip .find ∧ c.regs.rsp = l.childSP ∧
      CandidateFind.X86_64.continuation c = sitePC s.rip 83 ∧ lookup c = l.lookup ∧ needle c = l.view.base ∧
      lookupAt (reader c) l.lookup = lookupAt (reader s) l.lookup ∧
      StagedPeer l (reader c) r := by
  intro c
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [header.target] at eq
    rw [ready.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 83) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 83)) link
  refine ⟨rfl,link,pushed.find_return link,rfl,rfl,?_⟩
  have prior : DataSame l (reader c) (reader u) := by
    generalize c = child at pushed ⊢
    exact fun a hit => pushed.outside valid header.target a (hit.link valid)
  exact ⟨((prior.unchanged valid).trans before).lookup valid initial slot,prior.peer valid ready.peer⟩

theorem SearchRun.trace {ta tb : List CandidateFind.X86_64.Access}
    (valid : l.Valid) (hd : HeaderEntry l s) (hd' : HeaderEntry l t) (pc : s.rip = t.rip)
    (slot : l.lookupIndex = some idx)
    (initial : Initial l (reader s) q) (other : Initial l (reader t) q)
    (same : RowPublic l (reader s) (reader t))
    (fa : Unchanged l (reader u) (reader s)) (fb : Unchanged l (reader v) (reader t))
    (left : Buffered d s u r 80) (right : Buffered d t v r 80)
    (a : SearchRun g u y ta) (b : SearchRun h v z tb) : ta = tb := by
  have ca := find_fields valid hd slot initial fa left
  have cb := find_fields valid hd' slot other fb right
  obtain ⟨ea,_,_,da,_⟩ := a
  obtain ⟨eb,_,_,db,_⟩ := b
  generalize sendFind l s.rip u = ma at ca ea da
  generalize sendFind l t.rip v = mb at cb eb db
  obtain ⟨pcA,spA,retA,rowA,keyA,oldA,peerA⟩ := ca
  obtain ⟨pcB,spB,retB,rowB,keyB,oldB,peerB⟩ := cb
  have rows := same.transfer oldA oldB
  have pair := X86_64.discv5_candidate_find.equal.publicTrace
  simp only [CandidateFind.X86_64.requirements] at pair
  apply pair _ _ _ _ _ _ _ _ ea eb _ da db
  refine ⟨by rw [pcA,pcB,pc],spA.trans spB.symm,by rw [retA,retB,pc],
    rowA.trans rowB.symm,keyA.trans keyB.symm,?_,?_,?_⟩
  · rw [count,count,CandidateFind.X86_64.countAddress,CandidateFind.X86_64.countAddress,rowA,rowB]
    exact rows.count
  · intro k hk
    rw [request,request,keyA,keyB]
    exact (peerA.id k hk).trans (peerB.id k hk).symm
  · intro i hi k hk
    rw [count,CandidateFind.X86_64.countAddress,rowA] at hi
    rw [slotData,slotData,rowA,rowB]
    exact rows.slot_byte i hi k hk

end Discv5.NodesRecord.X86_64
