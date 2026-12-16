import Proofs.Discv5NodesRecordARM64Self
import Proofs.Discv5NodesRecordSelfLoan
import Requirements.Discv5ByteEqualARM64

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Requirements.ByteEqual.ARM64
open Discv5.Model.ByteEqual.ARM64 (readable Preserves)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.LogDistance.ARM64 (readNodeId)

variable {s : State} {l : Layout}

theorem equal_entry (v : l.Valid) (target : l.target = .arm64)
    (live : s.status = .Running) (sp : s.sp = l.childSP)
    (a : left s = l.selfId.base) (b : right s = l.output.base) (n : count s = 32)
    (image : Model.ByteEqual.ARM64.ImageLoaded s.pc s.mem) (valid : (codeExtent s).Valid)
    (state : readable s.mem l.selfId.base 32) (decoded : readable s.mem l.output.base 32)
    (aligned : (returnPC s).toNat % 4 = 0) (exec : s.mem.canExec (returnPC s) 4 = true)
    (outside : ∀ i : Fin 11, returnPC s ≠ s.pc + BitVec.ofNat 64 (4*i.val)) :
    Requirements.ByteEqual.ARM64.Entry s := by
  refine ⟨image,valid,live,?_,?_,?_,?_,?_,aligned,exec,outside⟩
  · rw [leftExtent,a,n]; exact (Layout.self_inside v).1
  · rw [rightExtent,b,n]; exact (Layout.decoded_span v).1
  · rw [a,n]; exact state
  · rw [b,n]; exact decoded
  · rw [sp,Layout.child_alignment v,target]; rfl

theorem equal_run (proof : Equal Requirements.ByteEqual.ARM64.requirements)
    {r : ENRDecode.CheckedRecord} {id : LogDistance.NodeId}
    (a : left s = l.selfId.base) (b : right s = l.output.base) (n : count s = 32)
    (self : readNodeId s.mem l.selfId.base = id) (published : Published (atBase s.mem l.output.base) r)
    (entry : Requirements.ByteEqual.ARM64.Entry s) :
    ∃ t tr, Completed s t tr ∧ tr.length = 229 ∧ Preserves s t ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running ∧
      t.readReg64 .x0 = (if decodedId r = id then 1 else 0) := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [Requirements.ByteEqual.ARM64.requirements] at term ref abi safe
  obtain ⟨t,tr,done,prefixRun,bound⟩ := (term s entry).1
  have result := ref s t tr entry done
  obtain ⟨mem,sp,live⟩ := (safe s entry).1 _ t prefixRun
  have keep := (abi s t tr entry done).2.1
  rw [retirementBudget,n] at bound
  refine ⟨t,tr,done,bound,keep,sp,mem,live,?_⟩
  have decoded : readNodeId s.mem l.output.base = decodedId r :=
    published.node_id (fun _ hi => NodeAdd.ARM64.node_id_at _ _ hi)
  rw [referenceResult,a,b,n] at result
  apply result.trans
  rw [← self,← decoded]
  exact identifier_check (fun _ hi => NodeAdd.ARM64.node_id_at _ _ hi)
    (fun _ hi => NodeAdd.ARM64.node_id_at _ _ hi)

end Discv5.NodesRecord.ARM64
