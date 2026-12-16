import Proofs.Discv5NodesRecordARM64Stage
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5NodesRecordARM64Reads
import Proofs.Discv5NodesRecordARM64Arrive
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in stack read32_agrees)

def stageReturn : Field → Site
  | .identifier => 87
  | .key => 92

structure StageLoad (l : Layout) (s : State) : Prop where
  image : Copy.ARM64.ImageLoaded (childPC s.pc .copy) s.mem
  outer : ∀ a, (copyCode s).Contains a → Outside l a
  valid : (copyCode s).Valid
  workSep : (copyCode s).Disjoint l.workspace
  stackSep : (copyCode s).Disjoint l.stack
  returnSep : ∀ f, ¬(copyCode s).Contains (sitePC s.pc (stageReturn f))
  read : s.mem.canRead l.output.base l.output.size = true
  write : s.mem.canWrite l.workspace.base l.workspace.size = true

variable {l : Layout} {s t : State}

theorem Retained.outer (keep : Retained l s t) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (out : Outside l a) (k : ¬l.stack.Contains a) : t.mem.cells a = s.mem.cells a := by
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun hit => k ((Layout.stack_partition v).1.2 a hit)
  exact (keep.cells a out).trans (spilled_cells h.save save)

theorem stage_access {f : Field} (v : l.Valid) (h : HeaderEntry l s)
    (loan : StageLoad l s) (keep : Retained l s t)
    (reads : Reads s.mem t.mem) (pc : t.pc = childPC s.pc .copy) (live : t.status = .Running)
    (dst : t.readReg64 .x0 = (f.dest l).base) (src : t.readReg64 .x1 = (f.source l).base)
    (len : t.readReg64 .x2 = BitVec.ofNat 64 f.width) (sp : t.sp = l.childSP)
    (ret : t.readReg64 .lr = sitePC s.pc (stageReturn f)) : Copy.ARM64.Entry t := by
  have image : Copy.ARM64.ImageLoaded t.pc t.mem := by
    rw [pc]
    intro i
    obtain ⟨align,exec,encoded⟩ := loan.image i
    refine ⟨align,?_,?_⟩
    · unfold Memory.canExec
      rw [same_grant keep.perm]
      exact exec
    · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
      intro j hj
      have inside : (copyCode s).Contains (childPC s.pc .copy + BitVec.ofNat 64 (4*i.val) + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        apply offset_in loan.valid
        change 4*i.val+j < 48
        have := i.isLt
        omega
      exact keep.outer v h _ (loan.outer _ inside)
        (loan.stackSep _ inside)
  have back := h.save.callerImage (stageReturn f)
  refine stage_entry (f := f) v h.target live dst src len sp image ?_ ?_ ?_ ?_ ?_ (reads _ _ loan.read) ?_
  · rw [pc]; exact loan.valid
  · rw [pc]; exact loan.workSep
  · rw [pc,ret]; exact loan.returnSep f
  · rw [ret]; exact back.1
  · rw [ret,Memory.canExec,same_grant keep.perm]; exact back.2.1
  · rw [Memory.canWrite,same_grant keep.perm]; exact loan.write

end Discv5.NodesRecord.ARM64
