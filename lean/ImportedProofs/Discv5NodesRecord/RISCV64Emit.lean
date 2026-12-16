import Proofs.Discv5NodesRecordRISCV64EmitLoad
import ImportedProofs.Discv5NodesRecord.RISCV64Search
import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import Proofs.Discv5NodesRecordRISCV64EmitFrame

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2800000 in
theorem Buffered.emit (proof : Equal EmitFound.RISCV64.requirements)
    (resume : Buffered d p base s u r 116) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (aligned : Sail.BitVec.access (childPC base .emit) 0 = 0#1)
    (apart : ∀ a b, l.workspace.Contains a ∨ l.stateRegion.Contains a →
      l.childStack.Contains b ∨ l.actions.Contains b → p.physical a ≠ p.physical b)
    (bufferAt : Action.RISCV64.buffer p (sendEmit l base u) = l.actions.base)
    (capacity : Action.RISCV64.capacity p (sendEmit l base u) = l.actions.size)
    (ready : QueueReady l (reader p s))
    (used : Action.RISCV64.used p (sendEmit l base u) = usedAt l (reader p s))
    (load : EmitLoad l p s base) :
    let c := (sendEmit l base u)
    EmitFound.RISCV64.Entry p l.actions.size c (childPC base .emit) ∧
    ∃ t trace, BodyReplay base (link s) u (emitTrace base) c ∧
      EmitFound.RISCV64.Completed (childPC base .emit) c t trace ∧
      trace.length ≤ 5000 ∧
      Buffered d p base s t r 118 ∧ InputsSame l (reader p t) (reader p u) ∧
      Encodes (EmitFound.RISCV64.targetContents p c) (decodedId r) ∧ EmitFound.RISCV64.Result p c t r.record := by
  intro c
  have encoded := ENRDecode.decodedRecordEncoding (OnAddNode.selection.mp resume.ok).2.1
  have small := (OnAddNode.valid_length resume.ok).2
  obtain ⟨path,kc⟩ := send_emit (resume.toCheckpoint.ready h loan) resume.pc resume.work aligned
  have args : c.regs.get? .x1 = some (sitePC base 118) ∧
      c.regs.get? .x10 = some l.workspace.base ∧ c.regs.get? .x20 = some l.view.base ∧
      scanFrame c = scanFrame u := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_⟩
    all_goals
      simp only [scanFrame,spare,c,sendEmit,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact advance_value _ _ _ _ (by decide) | exact resume.buffer
  obtain ⟨ret,work,buf,stable⟩ := args
  simp only [scanFrame,Prod.mk.injEq] at stable
  obtain ⟨sp,req,row,workAt,other⟩ := stable
  have scratch : Action.RISCV64.argScratch c = l.workspace.base := by simp [Action.RISCV64.argScratch,work]
  have kept : Retained l p base s c := ⟨resume.retained.cells⟩
  have resident : Resident d r (view p c).byteAt := resume.resident
  have before := after_local resume.live kc (show c.mem = u.mem from rfl)
  have captures := (resume.spareReady.of_eq other).saved ret (req.trans resume.request)
    (row.trans resume.lookup) buf (workAt.trans resume.work)
  have entry : EmitFound.RISCV64.Entry p l.actions.size c (childPC base .emit) :=
    emit_access (r := r) v h load kept before (read_put _ _ _) ret (sp.trans resume.sp) scratch
      small encoded resident.raw ready bufferAt capacity used work captures
  refine ⟨entry,?_⟩
  have cache := (emit_cache (p := p) (l := l) (s := c) (r := r) scratch small encoded resident.raw).1
  have identity := emit_identity (p := p) (l := l) (s := c) scratch resident.pub
  obtain ⟨t,trace,done,steps,result,abi,ram,_,preserve⟩ :=
    emit_run (r := r) (s := c) proof entry cache
  obtain ⟨keep,same⟩ := EmitRISCV64.frame (r := r) (u := c) v h.target (sp.trans resume.sp)
    bufferAt capacity cache result kept apart
  have data : InputsSame l (reader p t) (reader p u) := same
  have peer := data.peer v resume.peer
  have live := EmitRISCV64.platform (p := p) preserve ram
  have pc : t.regs.get? .PC = some (sitePC base 118) := by simpa [link,ret] using abi.1
  have gprs := abi.2.2
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,data.resident v resume.ok resume.resident,keep,pc,
    ⟨before.1.trans live.1,before.2.trans live.2⟩,abi.2.1.trans (sp.trans resume.sp),peer.endpoint,
    (gprs 11 (by decide)).trans (workAt.trans resume.work),
    (gprs 3 (by decide)).trans (req.trans resume.request),
    (gprs 4 (by decide)).trans (row.trans resume.lookup),
    resume.spareReady.of_eq ((spare_abi (preserve.registers .x13 rfl)
      (preserve.registers .x14 rfl) gprs).trans other)⟩,
    (gprs 5 (by decide)).trans buf,peer⟩,data,identity,result⟩

end Discv5.NodesRecord.RISCV64
