import Proofs.Discv5NodesRecordRISCV64InsertLoad
import ImportedProofs.Discv5NodesRecord.RISCV64Increment
import Proofs.Discv5NodesRecordRISCV64InsertFrame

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

set_option maxHeartbeats 2800000 in
theorem Buffered.insert (proof : Equal CandidateInsert.RISCV64.requirements)
    (resume : Buffered d p base s u r 121) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s) {idx : Nat} (slot : l.lookupIndex = some idx)
    (aligned : Sail.BitVec.access (childPC base .insert) 0 = 0#1)
    (apart : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b)
    (sameAddress : ∀ a b, DataByte l a → l.candidates.Contains b → p.physical a = p.physical b → a = b)
    (state : (reader p (sendInsert l base u)).word (l.workspace.base+8#64) = l.state)
    (limit : peerCount (reader p (sendInsert l base u)) l.lookup ≤ 16)
    (load : InsertLoad l p s base) :
    let c := (sendInsert l base u)
    CandidateInsert.RISCV64.Entry p c (childPC base .insert) ∧
    ∃ t trace, BodyReplay base (link s) u (insertTrace base) c ∧
      CandidateInsert.RISCV64.Completed (childPC base .insert) c t trace ∧
      trace.length ≤ 26000 ∧
      Buffered d p base s t r 125 ∧ DataSame l (reader p c) (reader p u) ∧
      RowFrame l (reader p t) (reader p u) ∧
      lookupAt (reader p t) l.lookup = {lookupAt (reader p c) l.lookup with
        active := (insertion (reader p c) l.selfId.base l.lookup l.view.base).2} := by
  intro c
  obtain ⟨path,kc⟩ := send_insert (resume.toCheckpoint.ready h loan) resume.pc resume.work resume.lookup resume.buffer aligned
  have args : c.regs.get? .x1 = some (sitePC base 125) ∧
      c.regs.get? .x10 = some l.workspace.base ∧ c.regs.get? .x11 = some l.lookup ∧
      c.regs.get? .x12 = some l.view.base ∧ c.regs.get? .x20 = some l.view.base ∧
      scanFrame c = scanFrame u := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_,?_⟩
    all_goals
      simp only [scanFrame,spare,c,sendInsert,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact advance_value _ _ _ _ (by decide) | exact resume.buffer
  obtain ⟨ret,work,lookupArg,viewArg,buf,stable⟩ := args
  simp only [scanFrame,Prod.mk.injEq] at stable
  obtain ⟨sp,req,row,workAt,other⟩ := stable
  have self : CandidateInsert.RISCV64.localId p c = l.selfId.base := by
    simp only [CandidateInsert.RISCV64.localId,CandidateInsert.RISCV64.context,
      CandidateInsert.RISCV64.scratch,work,Option.getD_some]
    exact congrArg (fun addr => addr+72#64) state
  have lookup : CandidateInsert.RISCV64.lookup c = l.lookup := by
    simp [CandidateInsert.RISCV64.lookup,lookupArg]
  have node : CandidateInsert.RISCV64.node c = l.view.base := by
    simp [CandidateInsert.RISCV64.node,viewArg]
  have saved : Retained l p base s c := ⟨resume.retained.cells⟩
  have before := after_local resume.live kc (show c.mem = u.mem from rfl)
  have captures := (resume.spareReady.of_eq other).saved ret (req.trans resume.request) (row.trans resume.lookup)
      buf (workAt.trans resume.work)
  have entry : CandidateInsert.RISCV64.Entry p c (childPC base .insert) :=
    insert_access v h load saved before (read_put _ _ _) ret slot
      (sp.trans resume.sp) work lookupArg viewArg state limit captures
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,active,abi,ram,kept,frame⟩ :=
    insert_run (s := c) proof self lookup node entry
  obtain ⟨keep,same,update⟩ := insert_frame v h.target slot saved (sp.trans resume.sp) lookup frame apart sameAddress
  have data : RowFrame l (reader p t) (reader p u) := same
  have peer := data.peer v resume.peer
  have pc : t.regs.get? .PC = some (sitePC base 125) := by simpa [link,ret] using abi.1
  have gprs := abi.2.2
  rw [active] at update
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,data.resident v resume.ok resume.resident,keep,pc,
    ⟨before.1.trans (insert_kept kept),before.2.trans ram⟩,abi.2.1.trans (sp.trans resume.sp),peer.endpoint,
    (gprs 11 (by decide)).trans (workAt.trans resume.work),
    (gprs 3 (by decide)).trans (req.trans resume.request),
    (gprs 4 (by decide)).trans (row.trans resume.lookup),
    resume.spareReady.of_eq ((insert_spare entry done).trans other)⟩,
    (gprs 5 (by decide)).trans buf,peer⟩,fun _ _ => rfl,data,update⟩

end Discv5.NodesRecord.RISCV64
