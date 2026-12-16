import Proofs.Discv5NodesRecordX86_64Self
import Proofs.Discv5NodesRecordSelfLoan
import Requirements.Discv5ByteEqualX86_64

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.Requirements.ByteEqual.X86_64
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.X86_64 (atBase)
open Discv5.LogDistance.X86_64 (readNodeId)

variable {s : Cpu} {l : Layout} {auth : Authority}

theorem equal_entry (v : l.Valid) (target : l.target = .x86_64)
    (live : s.ms = none) (sp : s.regs.rsp = l.childSP) (df : s.flags.df = false)
    (a : left s = l.selfId.base) (b : right s = l.output.base) (n : count s = 32)
    (image : Model.ByteEqual.X86_64.ImageLoaded s.rip s.mem) (valid : (codeExtent s).Valid)
    (fetch : Executable auth (codeExtent s))
    (state : Readable auth l.selfId) (decoded : Readable auth l.output)
    (link : Readable auth l.link)
    (ret : canonical (returnPC s) = true) (exec : auth.exec (returnPC s))
    (outside : ∀ i : Fin 14, returnPC s ≠ Model.ByteEqual.X86_64.sitePC s.rip i) :
    Requirements.ByteEqual.X86_64.Entry auth s := by
  have c : stackExtent s = l.link := by
    rw [stackExtent,Requirements.ByteEqual.X86_64.stack,sp,Layout.link,target]; rfl
  refine ⟨image,valid,fetch,live,?_,?_,?_,?_,?_,?_,?_,df,ret,exec,outside⟩
  · rw [leftExtent,a,n]; exact (Layout.self_inside v).1
  · rw [rightExtent,b,n]; exact (Layout.decoded_span v).1
  · rw [leftExtent,a,n]; exact state
  · rw [rightExtent,b,n]; exact fun x hit => decoded x ((Layout.decoded_span v).2 x hit)
  · rw [c]; exact (Layout.stack_partition v).2.1.1
  · rw [c]; exact link
  · rw [Requirements.ByteEqual.X86_64.stack,sp,Layout.child_alignment v,target]; rfl

theorem equal_run (proof : Equal Requirements.ByteEqual.X86_64.requirements)
    {r : ENRDecode.CheckedRecord} {id : LogDistance.NodeId}
    (a : left s = l.selfId.base) (b : right s = l.output.base) (n : count s = 32)
    (self : readNodeId s.mem l.selfId.base = id) (published : Published (atBase s.mem l.output.base) r)
    (entry : Requirements.ByteEqual.X86_64.Entry auth s) :
    ∃ t tr, Completed s t tr ∧ tr.length = 295 ∧ SavedRegisters s t ∧ StableMachineState s t ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rax = (if decodedId r = id then 1 else 0) := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [Requirements.ByteEqual.X86_64.requirements] at term ref abi safe
  obtain ⟨t,tr,done,bound⟩ := (term auth s entry).1
  have result := ref auth s t tr entry done
  obtain ⟨mem,live⟩ := (safe auth s entry).1 t tr done.1
  obtain ⟨_,sp,keep,stable⟩ := abi auth s t tr entry done
  rw [retirementBudget,n] at bound
  refine ⟨t,tr,done,bound,keep,stable,sp,mem,live,?_⟩
  have decoded : readNodeId s.mem l.output.base = decodedId r :=
    published.node_id (fun _ hi => NodeAdd.X86_64.node_id_at _ _ hi)
  rw [referenceResult,a,b,n] at result
  apply result.trans
  rw [← self,← decoded]
  exact identifier_check (fun _ hi => NodeAdd.X86_64.node_id_at _ _ hi)
    (fun _ hi => NodeAdd.X86_64.node_id_at _ _ hi)

end Discv5.NodesRecord.X86_64
