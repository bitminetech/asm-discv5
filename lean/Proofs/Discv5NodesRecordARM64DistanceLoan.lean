import Proofs.Discv5NodesRecordDistanceLoan
import Proofs.Discv5NodesRecordARM64Distance
import Requirements.Discv5LogDistanceARM64

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.LogDistance.ARM64 (leftBuffer rightBuffer code continuation Preserves readNodeId)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.ARM64 (atBase)

variable {s : State} {l : Layout}

theorem distance_entry (v : l.Valid) (target : l.target = .arm64)
    (live : s.status = .Running) (sp : s.sp = l.childSP)
    (left : s.readReg64 .x0 = l.request.base) (right : s.readReg64 .x1 = l.output.base)
    (loaded : LogDistance.ARM64.ImageLoaded s.pc s.mem) (valid : (code s).Valid)
    (req : s.mem.canRead l.request.base 152 = true)
    (decoded : s.mem.canRead l.output.base 3208 = true)
    (outside : ¬(code s).Contains (continuation s))
    (aligned : (continuation s).toNat % 4 = 0) (exec : s.mem.canExec (continuation s) 4 = true) :
    LogDistance.ARM64.Entry s := by
  have a : leftBuffer s = ⟨l.request.base,32⟩ := congrArg (fun x => Region.mk x 32) left
  have b : rightBuffer s = ⟨l.output.base,32⟩ := congrArg (fun x => Region.mk x 32) right
  refine ⟨live,loaded,valid,?_,?_,?_,?_,?_,outside,aligned,exec⟩
  · rw [a]; exact (Layout.responder_span v).1
  · rw [b]; exact (Layout.decoded_span v).1
  · intro i hi
    rw [a]
    exact ENREndpoint.ARM64.canRead_slice _ _ (8*i) 8 152 (by omega) req
  · intro i hi
    rw [b]
    exact ENREndpoint.ARM64.canRead_slice _ _ (8*i) 8 3208 (by omega) decoded
  · rw [sp,Layout.child_alignment v,target]; rfl

theorem distance_run (proof : Equal LogDistance.ARM64.requirements)
    {q : Request} {r : ENRDecode.CheckedRecord} (v : l.Valid)
    (left : (leftBuffer s).base = l.request.base) (right : (rightBuffer s).base = l.output.base)
    (responder : readNodeId s.mem l.request.base = q.responder)
    (req : RequestAt l s.mem.read8 q) (published : Published (atBase s.mem l.output.base) r)
    (entry : LogDistance.ARM64.Entry s) :
    ∃ t trace, LogDistance.ARM64.Completed s t trace ∧ trace.length ≤ 40 ∧
      t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t ∧ t.mem = s.mem ∧
      DistanceScan l t.mem.read8 q r (t.readReg64 .x0) := by
  have term := proof.termination
  have ref := proof.reference
  have abi := proof.abi
  have safe := proof.memorySafety
  simp only [LogDistance.ARM64.requirements] at term ref abi safe
  obtain ⟨t,tr,done,bound,_⟩ := term s entry
  have result := ref s t tr entry done
  have id : readNodeId s.mem l.output.base = decodedId r :=
    published.node_id (fun _ hi => NodeAdd.ARM64.node_id_at _ _ hi)
  rw [left,right,responder,id] at result
  have mem := (safe s t tr entry done).2
  obtain ⟨_,sp,live,keep⟩ := abi s t tr entry done
  refine ⟨t,tr,done,bound,sp,live,keep,mem,?_⟩
  rw [mem]
  exact distance_scan v req result

end Discv5.NodesRecord.ARM64
