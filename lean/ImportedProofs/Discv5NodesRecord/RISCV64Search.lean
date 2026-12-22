import Proofs.Discv5NodesRecordRISCV64FindLoad
import ImportedProofs.Discv5NodesRecord.RISCV64Buffered
import Proofs.Discv5NodesRecordRISCV64FindFrame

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3600000 in
theorem Buffered.search (proof : Equal CandidateFind.RISCV64.requirements)
    (resume : Buffered d p base s u r 112) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {idx : Nat} (slot : l.lookupIndex = some idx)
    (aligned : Sail.BitVec.access (childPC base .find) 0 = 0#1)
    (disjoint : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b)
    {q : Request} (init : Initial l (reader p s) q) (original : Unchanged l (reader p u) (reader p s))
    (load : FindLoad l p s base) :
    let c := sendFind l base u
    CandidateFind.RISCV64.Entry p c (childPC base .find) ∧
    ∃ t trace, BodyReplay base (link s) u (findTrace base) c ∧
      CandidateFind.RISCV64.Completed (childPC base .find) c t trace ∧
      trace.length ≤ CandidateFind.RISCV64.bound ∧
      Buffered d p base s t r 115 ∧ DataSame l (reader p t) (reader p u) ∧
      ∃ word : Address, t.regs.get? .x10 = some word ∧ (word ≠ 0 ↔ seenAt l (reader p u) = true) := by
  intro c
  obtain ⟨path,kc⟩ := send_find (resume.toCheckpoint.ready h loan) resume.pc resume.lookup resume.buffer aligned
  have args : c.regs.get? .x1 = some (sitePC base 115) ∧
      c.regs.get? .x10 = some l.lookup ∧ c.regs.get? .x11 = some l.view.base ∧
      c.regs.get? .x20 = some l.view.base ∧ scanFrame c = scanFrame u := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_⟩
    all_goals
      simp only [scanFrame,spare,c,sendFind,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact advance_value _ _ _ _ (by decide) | exact resume.buffer
  obtain ⟨ret,row,query,bufferAt,stable⟩ := args
  have left : CandidateFind.RISCV64.lookup c = l.lookup := by simp [CandidateFind.RISCV64.lookup,row]
  have right : CandidateFind.RISCV64.needle c = l.view.base := by simp [CandidateFind.RISCV64.needle,query]
  simp only [scanFrame,Prod.mk.injEq] at stable
  obtain ⟨sp,req,rowAt,work,other⟩ := stable
  have saved : Retained l p base s c := ⟨resume.retained.cells⟩
  have before := after_local resume.live kc (show c.mem = u.mem from rfl)
  have captures := (resume.spareReady.of_eq other).saved ret (req.trans resume.request) (rowAt.trans resume.lookup)
      bufferAt (work.trans resume.work)
  have entry : CandidateFind.RISCV64.Entry p c (childPC base .find) :=
    find_access v h load saved before (read_put _ _ _) ret slot
      init original (sp.trans resume.sp) row query captures
  refine ⟨entry,?_⟩
  obtain ⟨t,trace,done,steps,abi,⟨word,value⟩,result,frame⟩ :=
    find_run (s := c) proof v slot left right entry
  obtain ⟨keep,same,live⟩ := find_frame v h.target (sp.trans resume.sp) saved disjoint entry done abi frame
  have pc : t.regs.get? .PC = some (sitePC base 115) := by simpa [link,ret] using done.2
  have data : DataSame l (reader p t) (reader p u) := same
  have peer := data.peer v resume.peer
  have gprs := abi.2.2.1
  rw [value,Option.getD_some] at result
  exact ⟨t,trace,path,done,steps,⟨⟨resume.ok,data.resident v resume.ok resume.resident,keep,pc,
    ⟨before.1.trans live.1,before.2.trans live.2⟩,abi.2.1.trans (sp.trans resume.sp),peer.endpoint,
    (gprs 11 (by decide)).trans (work.trans resume.work),
    (gprs 3 (by decide)).trans (req.trans resume.request),
    (gprs 4 (by decide)).trans (rowAt.trans resume.lookup),
    resume.spareReady.of_eq ((spare_abi (abi.2.2.2.registers .x13 rfl)
      (abi.2.2.2.registers .x14 rfl) gprs).trans other)⟩,
    (gprs 5 (by decide)).trans bufferAt,peer⟩,data,word,value,result⟩

end Discv5.NodesRecord.RISCV64
