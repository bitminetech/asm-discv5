import Proofs.Discv5NodesRecordARM64EmitLoad
import ImportedProofs.Discv5NodesRecord.ARM64Search
import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import Proofs.Discv5NodesRecordARM64EmitFrame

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

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2800000 in
theorem Buffered.emit (proof : Equal EmitFound.ARM64.requirements)
    (action : Equal Action.ARM64.requirements) (copy : Equal Copy.ARM64.requirements)
    (zero : Equal Zero.ARM64.requirements)
    (resume : Buffered d s u r 97) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (bufferAt : Action.ARM64.buffer (sendEmit l s.pc u) = l.actions.base)
    (capacity : Action.ARM64.capacity (sendEmit l s.pc u) = l.actions.size)
    (ready : QueueReady l (reader s))
    (used : Action.ARM64.used (sendEmit l s.pc u) = usedAt l (reader s))
    (load : EmitLoad l s) :
    let c := (sendEmit l s.pc u)
    EmitFound.ARM64.Entry l.actions.size c ∧
    ∃ t trace, Replay s.pc (continuation s) u (emitTrace s.pc) c ∧
      EmitFound.ARM64.Completed c t trace ∧
      trace.length ≤ 3046 ∧
      Buffered d s t r 99 ∧ InputsSame l (reader t) (reader u) ∧
      Encodes (EmitFound.ARM64.idBytes c) (decodedId r) ∧ EmitFound.ARM64.Result c t r.record := by
  intro c
  have encoded := ENRDecode.decodedRecordEncoding (OnAddNode.selection.mp resume.ok).2.1
  have small := (OnAddNode.valid_length resume.ok).2
  have cursor : Cursor s 97 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_emit h.save cursor resume.work
  have scratch : EmitFound.ARM64.scratch c = l.workspace.base := rfl
  have kept : Retained l s c := ⟨resume.retained.cells,resume.retained.perm⟩
  have resident : Resident d r c.mem.read8 := resume.resident
  have entry : EmitFound.ARM64.Entry l.actions.size c :=
    emit_access (r := r) v h load kept resume.reads rfl rfl resume.sp scratch
      small encoded resident.raw ready bufferAt capacity used resume.live
  refine ⟨entry,?_⟩
  have cache := (emit_cache (l := l) (s := c) (r := r) scratch small encoded resident.raw).1
  have identity := emit_identity (l := l) (s := c) scratch resident.pub
  obtain ⟨t,trace,done,steps,result,abi,perm,_,_⟩ :=
    emit_run (r := r) (s := c) proof entry cache
  obtain ⟨keep,same⟩ := EmitARM64.frame (r := r) (u := c) v h.target resume.sp
    bufferAt capacity cache result kept perm
  have data : InputsSame l (reader t) (reader u) := same
  have peer := data.peer v resume.peer
  obtain ⟨platform,x18,read⟩ := EmitARM64.platform action copy zero entry done
  have regs := abi.2.2.2
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,
    resume.staging.keep v (fun a hit _ => data a (.inl hit)),
    data.resident v resume.ok resume.resident,keep,abi.2.1,
    abi.1,abi.2.2.1.trans resume.sp,peer.endpoint,(regs 28 (by decide) (by decide)).trans resume.work,
    (regs 20 (by decide) (by decide)).trans resume.request,(regs 21 (by decide) (by decide)).trans resume.lookup,
    platform.trans resume.platform,x18.trans resume.fixed,resume.reads.trans read⟩,
    (regs 22 (by decide) (by decide)).trans resume.buffer,peer⟩,data,identity,result⟩

end Discv5.NodesRecord.ARM64
