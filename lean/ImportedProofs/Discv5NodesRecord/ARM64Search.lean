import Proofs.Discv5NodesRecordARM64FindLoad
import ImportedProofs.Discv5NodesRecord.ARM64Buffered
import Proofs.Discv5NodesRecordARM64FindFrame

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3600000 in
theorem Buffered.search (proof : Equal CandidateFind.ARM64.requirements) (cmp : CandidateFind.ARM64.CheckedCompare)
    (resume : Buffered d s u r 93) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    {q : Request} (init : Initial l (reader s) q) (original : Unchanged l (reader u) (reader s))
    (load : FindLoad l s) :
    let c := sendFind l s.pc u
    CandidateFind.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (findTrace s.pc) c ∧
      CandidateFind.ARM64.Completed c t trace ∧
      trace.length ≤ CandidateFind.ARM64.bound ∧
      Buffered d s t r 96 ∧ DataSame l (reader t) (reader u) ∧
      ∃ word : Address, t.readReg64 .x0 = word ∧ (word ≠ 0 ↔ seenAt l (reader u) = true) := by
  intro c
  have cursor : Cursor s 93 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_find h.save cursor resume.lookup resume.buffer
  have keptIn : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  have entry : CandidateFind.ARM64.Entry c :=
    find_access v h load keptIn resume.reads rfl rfl slot init original resume.live resume.sp rfl rfl
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,abi,result,_,_,_,_⟩ :=
    find_run (s := c) proof v slot rfl rfl entry
  have saved : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  obtain ⟨keep,same,platform⟩ := find_frame (u := c) cmp v h.target resume.sp saved entry done
  have data : DataSame l (reader t) (reader u) := same
  have peer := data.peer v resume.peer
  have regs := abi.2.2.2
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,
    resume.staging.keep v (fun a hit _ => data a (.inl hit)),
    data.resident v resume.ok resume.resident,keep,done.2,
    abi.2.2.1,abi.2.1.trans resume.sp,peer.endpoint,(regs 28 rfl).trans resume.work,
    (regs 20 rfl).trans resume.request,(regs 21 rfl).trans resume.lookup,platform.trans resume.platform,
    (regs 18 rfl).trans resume.fixed,resume.reads.trans (Reads.find (u := c) cmp entry done)⟩,(regs 22 rfl).trans resume.buffer,peer⟩,
    data,_,rfl,result⟩

end Discv5.NodesRecord.ARM64
