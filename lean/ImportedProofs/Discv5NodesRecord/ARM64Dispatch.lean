import ImportedProofs.Discv5NodesRecord.ARM64Early
import ImportedProofs.Discv5NodesRecord.ARM64Measure

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {t u : State} {q : Request}

theorem Retained.drop (keep : Retained l s u) (v : l.Valid) (h : HeaderEntry l s)
    (mem : t.mem = u.mem) (restored : Restored s t)
    (same : Unchanged l (reader u) (reader s))
    (ref : reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor = ignored (inputAt l (reader s) q)) :
    Dropped l s t q := by
  refine ⟨restored,?_,?_,(unchanged_mem mem).trans same,ref⟩
  · intro a out apart
    rw [mem]
    exact keep.external v h a out apart
  · intro a
    rw [mem,keep.perm]

theorem DecodeResume.dispatch (resume : DecodeResume d s u)
    (e : FrontLoad d s images) (stage : StageBytes d s u.mem) :
    (∃ t r, Replay s.pc (continuation s) u (selectTrace s.pc ++ endpointTrace s.pc) t ∧
      Unchanged l (reader t) (reader s) ∧ EndpointSite d s t r) ∨
    (∃ t, Replay s.pc (continuation s) u (selectTrace s.pc ++ finishTrace s) t ∧
      (u.readReg64 .x0 ≠ 0#64) ∧ ∀ q, Dropped l s t q) := by
  have same := resume.unchanged e.valid e.header
  by_cases zero : u.readReg64 .x0 = 0#64
  · obtain ⟨t,r,path,unchanged,site⟩ :=
      resume.pass e.valid e.header e.returnSite stage zero
    exact .inl ⟨t,r,path,(unchanged.unchanged e.valid).trans same,site⟩
  · obtain ⟨ref,t,path,pc,sp,live,mem,_,saved,fixed,platform⟩ :=
      resume.reject e.valid e.header e.returnSite zero
    exact .inr ⟨t,path,zero,fun _ => (resume.retained e.valid).drop e.valid e.header mem
      ⟨pc,sp,live,saved,fixed,platform⟩ same (ref _)⟩

end Discv5.NodesRecord.ARM64
