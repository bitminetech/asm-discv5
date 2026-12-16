import Proofs.Discv5NodesRecordRISCV64Self
import Proofs.Discv5NodesRecordSelfLoan
import Requirements.Discv5ByteEqualRISCV64

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D Discv5.Baseline
open Discv5.Requirements.ByteEqual.RISCV64
open Discv5.Model.ByteEqual.RISCV64 (left right remaining link pc entryAlignment ReplayEnvironment Preserves)
open Discv5.LogDistance.RISCV64 (Machine readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.RISCV64 (atBase)

variable {s : Machine} {l : Layout} {p : Placement}

theorem equal_entry (v : l.Valid) (target : l.target = .riscv64)
    (sp : s.regs.get? .x2 = some l.childSP)
    (a : s.regs.get? .x10 = some l.selfId.base) (b : s.regs.get? .x11 = some l.output.base)
    (size : s.regs.get? .x12 = some 32#64)
    (ram : ReplayEnvironment (view p s) s (pc s) l.selfId ⟨l.output.base,32⟩)
    (aligned : (pc s).toNat % entryAlignment = 0) (current : s.regs.get? .PC = some (pc s))
    (ret : s.regs.get? .x1 = some (link s)) (even : Sail.BitVec.access (link s) 0 = 0#1)
    (exec : (view p s).executable (link s))
    (outside : ∀ i ∈ Model.ByteEqual.RISCV64.sites, link s ≠ pc s + BitVec.ofNat 64 i.offset) :
    Requirements.ByteEqual.RISCV64.Entry (view p s) s := by
  have lhs : left s = l.selfId.base := by simp [left,a]
  have rhs : right s = l.output.base := by simp [right,b]
  have len : remaining s = 32#64 := by simp [remaining,size]
  have n : Requirements.ByteEqual.RISCV64.count s = 32 := by rw [Requirements.ByteEqual.RISCV64.count,len]; rfl
  refine ⟨?_,aligned,current,?_,?_,?_,ret,?_,?_,⟨l.childSP,sp,?_⟩,even,exec,outside⟩
  · rw [leftExtent,rightExtent,lhs,rhs,n]; exact ram
  · rw [lhs]; exact a
  · rw [rhs]; exact b
  · rw [len]; exact size
  · rw [leftExtent,lhs,n]; exact (Layout.self_inside v).1
  · rw [rightExtent,rhs,n]; exact (Layout.decoded_span v).1
  · rw [Layout.child_alignment v,target]; rfl

theorem equal_kept {t : Machine} (h : Preserves s t) : Kept s t := by
  refine ⟨?_,h.tags,h.output,h.counter,h.choice⟩
  intro reg fixed
  apply h.registers
  cases reg <;> first | rfl | contradiction

theorem equal_run (proof : Equal Requirements.ByteEqual.RISCV64.requirements)
    {r : ENRDecode.CheckedRecord} {id : LogDistance.NodeId}
    (a : left s = l.selfId.base) (b : right s = l.output.base) (n : Requirements.ByteEqual.RISCV64.count s = 32)
    (self : readNodeId (view p s) l.selfId.base = id)
    (published : Published (atBase (view p s) l.output.base) r)
    (entry : Requirements.ByteEqual.RISCV64.Entry (view p s) s) :
    ∃ t tr, Completed s t tr ∧ tr.length = 292 ∧ Preserves s t ∧ Kept s t ∧ t.mem = s.mem ∧
      t.regs.get? .x10 = some (if decodedId r = id then 1 else 0) := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  simp only [Requirements.ByteEqual.RISCV64.requirements] at term ref abi
  obtain ⟨t,tr,done,bound⟩ := (term _ s entry).1
  have result := ref _ s t tr entry done
  have keep := (abi _ s t tr entry done).2
  rw [retirementBudget,n] at bound
  refine ⟨t,tr,done,bound,keep,equal_kept keep,keep.memory,?_⟩
  have decoded : readNodeId (view p s) l.output.base = decodedId r :=
    published.node_id (fun _ hi => NodeAdd.RISCV64.node_id_byte _ _ hi)
  rw [referenceResult,a,b,n] at result
  rw [result,← self,← decoded]
  exact congrArg some (identifier_check (fun _ hi => NodeAdd.RISCV64.node_id_byte _ _ hi)
    (fun _ hi => NodeAdd.RISCV64.node_id_byte _ _ hi))

end Discv5.NodesRecord.RISCV64
