import Proofs.Discv5NodesRecordARM64InsertLoad
import ImportedProofs.Discv5NodesRecord.ARM64Increment
import Proofs.Discv5NodesRecordARM64InsertPlatform

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

set_option maxHeartbeats 2800000 in
theorem Buffered.insert (proof : Equal CandidateInsert.ARM64.requirements)
    (resume : Buffered d s u r 102) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s) {idx : Nat} (slot : l.lookupIndex = some idx)
    (state : (reader (sendInsert l s.pc u)).word (l.workspace.base+8#64) = l.state)
    (limit : peerCount (reader (sendInsert l s.pc u)) l.lookup ≤ 16)
    (load : InsertLoad l s) :
    let c := (sendInsert l s.pc u)
    CandidateInsert.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (insertTrace s.pc) c ∧
      CandidateInsert.ARM64.Completed c t trace ∧
      trace.length ≤ CandidateInsert.ARM64.retirementBudget ∧
      Buffered d s t r 106 ∧ DataSame l (reader c) (reader u) ∧
      RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
        active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2} := by
  intro c
  have cursor : Cursor s 102 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_insert h.save cursor resume.work resume.lookup resume.buffer
  have self : CandidateInsert.ARM64.localId c = l.selfId.base :=
    congrArg (fun addr => addr+72#64) state
  have keptIn : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  have entry : CandidateInsert.ARM64.Entry c :=
    insert_access v h load keptIn resume.reads rfl rfl slot resume.sp rfl rfl rfl state limit resume.live
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,active,abi,frame,perm,_,_⟩ :=
    insert_run (s := c) proof self rfl rfl entry
  have saved : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  obtain ⟨keep,same,update⟩ := insert_frame v h.target slot saved resume.sp rfl frame perm
  have data : RowFrame l (reader t) (reader u) := same
  have peer := data.peer v resume.peer
  obtain ⟨platform,x18,read⟩ := InsertARM64.platform proof entry done
  have regs := abi.2.2.2
  rw [active] at update
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,
    resume.staging.keep v (fun a hit _ => data.workspace v a hit),
    data.resident v resume.ok resume.resident,keep,abi.1,
    abi.2.2.1,abi.2.1.trans resume.sp,peer.endpoint,(regs 28 (by decide) (by decide)).trans resume.work,
    (regs 20 (by decide) (by decide)).trans resume.request,(regs 21 (by decide) (by decide)).trans resume.lookup,
    platform.trans resume.platform,x18.trans resume.fixed,resume.reads.trans read⟩,
    (regs 22 (by decide) (by decide)).trans resume.buffer,peer⟩,fun _ _ => rfl,data,update⟩

end Discv5.NodesRecord.ARM64
