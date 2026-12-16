import ImportedProofs.Discv5NodesRecord.X86_64EmitTrace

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


structure InsertFields (l : Layout) (s c : Cpu) (q : Request)
    (r : ENRDecode.CheckedRecord) : Prop where
  pc : c.rip = childPC s.rip .insert
  sp : c.regs.rsp = l.childSP
  ret : CandidateInsert.X86_64.continuation c = sitePC s.rip 92
  work : CandidateInsert.X86_64.scratch c = l.workspace.base
  self : CandidateInsert.X86_64.localId c = l.selfId.base
  row : CandidateInsert.X86_64.lookup c = l.lookup
  node : CandidateInsert.X86_64.node c = l.view.base
  localNode : (reader c).node l.selfId.base = (inputAt l (reader s) q).table.localId
  incoming : (reader c).node l.view.base = decodedId r
  keys : RowPublic l (reader c) (reader s)

private theorem insert_fields (valid : l.Valid) (header : HeaderEntry l s)
    (init : Initial l (reader s) q) (ready : Buffered d s u r 88)
    (frame : RoutingFrame l (reader u) (reader s))
    (prior : DataSame l (reader (sendInsert l s.rip u)) (reader u))
    (keys : RowPublic l (reader (sendInsert l s.rip u)) (reader s)) :
    InsertFields l s (sendInsert l s.rip u) q r := by
  let c := sendInsert l s.rip u
  obtain ⟨state,id⟩ := ((prior.row.routing valid).trans frame).table valid init
  have incoming := (prior.peer valid ready.peer).node
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [header.target] at eq
    rw [ready.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 92) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 92)) link
  exact ⟨rfl,link,pushed.return_pc link,rfl,congrArg (fun addr => addr+72#64) state,
    rfl,rfl,id,incoming,keys⟩

theorem RecordRun.insert_fields {events : EmitFound.X86_64.Transcript} {tr : List CandidateInsert.X86_64.Access}
    (run : RecordRun d r g u y events tr)
    (valid : l.Valid) (header : HeaderEntry l s) (slot : l.lookupIndex = some idx)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s)) :
    ∃ c, CandidateInsert.X86_64.Entry g.insertGrant c ∧
      CandidateInsert.X86_64.Completed c y tr ∧ InsertFields l s c q r := by
  obtain ⟨_,b,_,_,_,_,kept,_,_,_,_,_,_,row,_,afterCount,frame,update,child,_,ins,_,_,prior,_⟩ := run
  have common := (frame.routing valid).trans ((kept.routing valid).trans before.routing)
  have inc := counted_before_insert valid init slot row update prior
  refine ⟨_,child,ins,Discv5.NodesRecord.X86_64.insert_fields valid header init afterCount common prior ?_⟩
  unfold RowPublic
  rw [inc]
  rfl

end Discv5.NodesRecord.X86_64
