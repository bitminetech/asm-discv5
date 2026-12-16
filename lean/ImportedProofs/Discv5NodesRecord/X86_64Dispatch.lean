import ImportedProofs.Discv5NodesRecord.X86_64Early
import ImportedProofs.Discv5NodesRecord.X86_64Measure

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {t u : Cpu} {q : Request}

theorem Retained.drop (keep : Retained d s u) (v : l.Valid) (h : HeaderEntry l s)
    (mem : t.mem = u.mem) (restored : Restored s t)
    (same : Unchanged l (reader u) (reader s))
    (ref : reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor = ignored (inputAt l (reader s) q)) :
    Dropped l s t q := by
  refine ⟨restored,?_,(unchanged_mem mem).trans same,ref⟩
  · intro a out apart
    rw [mem]
    exact keep.external v h a out apart

theorem DecodeResume.dispatch (resume : DecodeResume d s u)
    (e : FrontLoad d s mode)
    (exit : canonical (sitePC s.rip 96) = true)
    (valid : canonical (childPC s.rip .endpoint) = true) :
    (∃ t r, Replay s.rip (continuation s) u (selectTrace s.rip ++ endpointTrace l s.rip) t ∧
      Unchanged l (reader t) (reader s) ∧ EndpointSite d s t r) ∨
    (∃ t, Replay s.rip (continuation s) u (selectTrace s.rip ++ finishTrace s) t ∧
      (u.regs.rax ≠ 0#64) ∧ ∀ q, Dropped l s t q) := by
  have same := resume.unchanged e.valid e.header
  by_cases zero : u.regs.rax = 0#64
  · obtain ⟨t,r,path,unchanged,site⟩ :=
      resume.pass e.valid e.header e.returnSite exit valid zero
    exact .inl ⟨t,r,path,(unchanged.unchanged e.valid).trans same,site⟩
  · obtain ⟨ref,t,path,pc,sp,live,mem,_,saved,platform⟩ :=
      resume.reject e.valid e.header e.returnSite exit zero
    exact .inr ⟨t,path,zero,fun _ => (resume.retained e.valid).drop e.valid e.header mem
      ⟨pc,sp,live,saved,platform⟩ same (ref _)⟩

end Discv5.NodesRecord.X86_64
