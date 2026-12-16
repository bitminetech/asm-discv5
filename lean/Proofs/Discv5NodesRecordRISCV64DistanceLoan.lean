import Proofs.Discv5NodesRecordDistanceLoan
import Proofs.Discv5NodesRecordRISCV64Distance
import Requirements.Discv5LogDistanceRISCV64

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine pointer rightPointer link textRegion byteLoan
  LoadedImage LinuxBoundary EnvironmentSame readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.RISCV64 (atBase)

variable {s : Machine} {l : Layout} {p : Placement} {base : Address}

theorem distance_entry (v : l.Valid) (target : l.target = .riscv64)
    (pc : s.regs.get? .PC = some base) (sp : s.regs.get? .x2 = some l.childSP)
    (left : s.regs.get? .x10 = some l.request.base) (right : s.regs.get? .x11 = some l.output.base)
    (aligned : base.toNat % 4 = 0) (valid : (textRegion base).Valid)
    (loaded : LoadedImage (view p s) base)
    (ra : s.regs.get? .x1 = some (link s)) (even : (link s).toNat % 2 = 0)
    (outside : ¬(textRegion base).Contains (link s)) (exec : (view p s).executable (link s))
    (req : LinuxBoundary (view p s) s (textRegion base) (byteLoan l.request.base))
    (decoded : LinuxBoundary (view p s) s (textRegion base) (byteLoan l.output.base)) :
    LogDistance.RISCV64.Entry (view p s) s base := by
  have a : pointer s = l.request.base := by simp [pointer,left]
  have b : rightPointer s = l.output.base := by simp [rightPointer,right]
  refine ⟨pc,aligned,valid,?_,?_,loaded,?_,?_,⟨l.childSP,sp,?_⟩,ra,even,outside,exec,?_,?_⟩
  · rw [a]; exact (Layout.responder_span v).1
  · rw [b]; exact (Layout.decoded_span v).1
  · rw [a]; exact left
  · rw [b]; exact right
  · rw [Layout.child_alignment v,target]; rfl
  · rw [a]; exact req
  · rw [b]; exact decoded

theorem distance_kept {t : Machine} (same : EnvironmentSame s t) : Kept s t := by
  refine ⟨?_,same.tags,same.effects,same.counter,same.choice⟩
  intro reg fixed
  apply same.protectedRegisters
  cases reg <;> first | rfl | contradiction

theorem distance_run (proof : Equal LogDistance.RISCV64.requirements)
    {q : Request} {r : ENRDecode.CheckedRecord} (v : l.Valid)
    (left : pointer s = l.request.base) (right : rightPointer s = l.output.base)
    (responder : readNodeId (view p s) l.request.base = q.responder)
    (req : RequestAt l (view p s).byteAt q) (published : Published (atBase (view p s) l.output.base) r)
    (entry : LogDistance.RISCV64.Entry (view p s) s base) :
    ∃ t trace word, LogDistance.RISCV64.Completed base s t trace ∧ trace.length ≤ 315 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ EnvironmentSame s t ∧ Kept s t ∧ t.mem = s.mem ∧
      t.regs.get? .x10 = some word ∧ DistanceScan l (view p t).byteAt q r word := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [LogDistance.RISCV64.requirements] at term ref abi safe
  obtain ⟨t,tr,done,bound,_⟩ := term _ s base entry
  have result := ref _ s base t tr entry done
  have id : readNodeId (view p s) l.output.base = decodedId r :=
    published.node_id (fun _ hi => NodeAdd.RISCV64.node_id_byte _ _ hi)
  rw [left,right,responder,id] at result
  have mem := (safe _ s base t tr entry done).2
  obtain ⟨_,sp,_,keep⟩ := abi _ s base t tr entry done
  refine ⟨t,tr,_,done,bound,sp,keep,distance_kept keep,mem,result,?_⟩
  have bytes : (view p t).byteAt = (view p s).byteAt := by
    funext a
    change t.mem[(p.physical a).toNat]?.getD 0 = s.mem[(p.physical a).toNat]?.getD 0
    rw [mem]
  rw [bytes]
  exact distance_scan v req rfl

end Discv5.NodesRecord.RISCV64
