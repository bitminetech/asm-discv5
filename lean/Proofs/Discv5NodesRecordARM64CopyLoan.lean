import Proofs.Discv5NodesRecordARM64Arrive
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in stack read32_agrees)

def copyCode (s : State) : Region := ⟨childPC s.pc .copy,48⟩

structure CopyLoad (l : Layout) (s : State) : Prop where
  image : Copy.ARM64.ImageLoaded (childPC s.pc .copy) s.mem
  valid : (copyCode s).Valid
  workSep : (copyCode s).Disjoint l.workspace
  stackSep : (copyCode s).Disjoint l.stack
  returnSep : ¬(copyCode s).Contains (sitePC s.pc 41)
  read : s.mem.canRead l.message.base l.message.size = true
  write : s.mem.canWrite l.workspace.base l.workspace.size = true

variable {l : Layout} {d : Descriptor l} {s t : State}

theorem CopySite.outside (site : CopySite d s t) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (w : ¬l.record.Contains a) (k : ¬l.stack.Contains a) : t.mem.cells a = s.mem.cells a := by
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun hit => k ((Layout.stack_partition v).1.2 a hit)
  exact (site.frame a w).trans (spilled_cells h.save save)

theorem same_grant {m n : Memory} (same : ∀ a, n.perm a = m.perm a)
    (test : Option Perm → Bool) (a : Address) (size : Nat) :
    n.allPerm test a size = m.allPerm test a size := by
  induction size generalizing a with
  | zero => rfl
  | succ size ih =>
    simp only [Memory.allPerm,same,ih]

theorem CopySite.entry (site : CopySite d s t) (v : l.Valid) (h : HeaderEntry l s)
    (small : d.wire.size ≤ 300) (loan : CopyLoad l s) : Copy.ARM64.Entry t := by
  have image : Copy.ARM64.ImageLoaded t.pc t.mem := by
    rw [site.pc]
    intro i
    obtain ⟨align,exec,encoded⟩ := loan.image i
    refine ⟨align,?_,?_⟩
    · unfold Memory.canExec
      rw [same_grant site.perm]
      exact exec
    · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
      intro j hj
      have inside : (copyCode s).Contains (childPC s.pc .copy + BitVec.ofNat 64 (4*i.val) + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        apply offset_in loan.valid
        change 4*i.val+j < 48
        have := i.isLt
        omega
      exact site.outside v h _ (fun hit => loan.workSep _ inside ((Layout.record_inside v).2 _ hit))
        (loan.stackSep _ inside)
  have ret := h.save.callerImage 41
  refine copy_entry (d := d) v h.target small site.live site.dst site.src site.len site.sp image ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [site.pc]; exact loan.valid
  · rw [site.pc]; exact loan.workSep
  · rw [site.pc,site.ret]; exact loan.returnSep
  · rw [site.ret]; exact ret.1
  · rw [site.ret,Memory.canExec,same_grant site.perm]; exact ret.2.1
  · apply Eq.trans _ loan.read
    apply ENREndpoint.ARM64.canRead_same
    intro i hi
    have inside := offset_in (Layout.message_inside v).1 hi
    exact site.outside v h _ (fun hit => Layout.message_record v _ inside hit) (v.workspaceStack _ ((Layout.message_inside v).2 _ inside))
  · rw [Memory.canWrite,same_grant site.perm]; exact loan.write

end Discv5.NodesRecord.ARM64
