import ImportedProofs.Discv5NodesRecord.X86_64SearchTrace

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


private theorem emit_fields (valid : l.Valid) (header : HeaderEntry l s)
    (ready : Buffered d s u r 85) :
    let c := sendEmit l s.rip u
    c.rip = childPC s.rip .emit ∧ c.regs.rsp = l.childSP ∧
      EmitFound.X86_64.continuation c = sitePC s.rip 87 ∧ c.regs.rdi = l.workspace.base ∧
      EmitFound.X86_64.cachedOffset c = 24#64 ∧ EmitFound.X86_64.cachedLength c = d.wire.size := by
  intro c
  have encoded := ENRDecode.decodedRecordEncoding (OnAddNode.selection.mp ready.ok).2.1
  have small := (OnAddNode.valid_length ready.ok).2
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [header.target] at eq
    rw [ready.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 87) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 87)) link
  have prior : DataSame l (reader c) (reader u) := by
    generalize c = child at pushed ⊢
    exact fun a hit => pushed.outside valid header.target a (hit.link valid)
  have resident := prior.resident valid ready.ok ready.resident
  exact ⟨rfl,link,pushed.emit_return link,rfl,
    (emit_cache (l := l) (s := c) (r := r) rfl small encoded resident.raw).2⟩

theorem RecordRun.emit_trace {ea eb : EmitFound.X86_64.Transcript} {ia ib : List CandidateInsert.X86_64.Access}
    (valid : l.Valid) (hd : HeaderEntry l s) (hd' : HeaderEntry l t) (pc : s.rip = t.rip)
    (used : usedAt l (reader s) = usedAt l (reader t))
    (left : Buffered d s u r 85) (right : Buffered d t v r 85)
    (a : RecordRun d r g u y ea ia) (b : RecordRun d r h v z eb ib) : ea = eb := by
  have ca := emit_fields valid hd left
  have cb := emit_fields valid hd' right
  obtain ⟨entryA,_,_,da,_,_,_,_,_,bufA,capA,usedA,_⟩ := a
  obtain ⟨entryB,_,_,db,_,_,_,_,_,bufB,capB,usedB,_⟩ := b
  generalize sendEmit l s.rip u = ma at ca entryA da bufA capA usedA
  generalize sendEmit l t.rip v = mb at cb entryB db bufB capB usedB
  obtain ⟨pcA,sa,ra,wa,oa,la⟩ := ca
  obtain ⟨pcB,sb,rb,wb,ob,lb⟩ := cb
  have pair := EmitFound.X86_64.public_trace_between X86_64.discv5_action.equal X86_64.discv5_copy.equal
  apply pair _ _ _ _ _ _ _ _ _ entryA entryB _ da db
  exact ⟨by rw [pcA,pcB,pc],sa.trans sb.symm,by rw [ra,rb,pc],wa.trans wb.symm,
    oa.trans ob.symm,la.trans lb.symm,congrArg (fun a => a + 16#64) (wa.trans wb.symm),
    bufA.trans bufB.symm,capA.trans capB.symm,usedA.trans (used.trans usedB.symm)⟩

end Discv5.NodesRecord.X86_64
