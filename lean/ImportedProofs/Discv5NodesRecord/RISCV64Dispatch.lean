import ImportedProofs.Discv5NodesRecord.RISCV64Early
import ImportedProofs.Discv5NodesRecord.RISCV64Measure

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t u : Machine} {q : Request}

theorem Retained.drop (keep : Retained l p base s u) (h : HeaderEntry l p s base)
    (mem : t.mem = u.mem) (restored : Restored p s t)
    (same : Unchanged l (reader p u) (reader p s))
    (ref : reference decompressKey verifySignature (inputAt l (reader p s) q) l.descriptor = ignored (inputAt l (reader p s) q)) :
    Dropped l p s t q := by
  refine ⟨restored,?_,(unchanged_mem mem).trans same,ref⟩
  · intro a out apart
    rw [mem]
    exact keep.external h a out apart

theorem DecodeResume.dispatch (resume : DecodeResume d p base s u)
    (e : FrontLoad d p base s linked)
    (distinct : ∀ a b, FixedByte l a → l.workspace.Contains b → p.physical a = p.physical b → a = b)
    (separate : ∀ a b, FixedByte l a → l.childStack.Contains b ∨ (stack s).Contains b →
      p.physical a ≠ p.physical b)
    (aligned : Sail.BitVec.access (childPC base .endpoint) 0 = 0#1) :
    (∃ t r, BodyReplay base (link s) u (selectTrace base ++ endpointTrace base) t ∧
      Unchanged l (reader p t) (reader p s) ∧ EndpointSite d p base s t r) ∨
    (∃ t, BodyReplay base (link s) u (selectTrace base ++ exitTrace s base) t ∧
      (∃ status, u.regs.get? .x10 = some status ∧ status ≠ 0#64) ∧ ∀ q, Dropped l p s t q) := by
  have same := resume.unchanged e.valid e.header distinct separate
  obtain ⟨status,reg,_⟩ := resume.result
  by_cases zero : status = 0#64
  · obtain ⟨t,r,path,unchanged,site⟩ :=
      resume.pass e.valid e.header e.returnSite aligned (reg.trans (congrArg some zero))
    exact .inl ⟨t,r,path,(unchanged.unchanged e.valid).trans same,site⟩
  · obtain ⟨ref,t,path,live,mem,pc,_,sp,saved⟩ :=
      resume.reject e.valid e.header e.returnSite reg zero
    exact .inr ⟨t,path,⟨status,reg,zero⟩,fun _ => (resume.retained e.valid).drop e.header mem
      ⟨live,pc,sp,saved⟩ same (ref _)⟩

end Discv5.NodesRecord.RISCV64
