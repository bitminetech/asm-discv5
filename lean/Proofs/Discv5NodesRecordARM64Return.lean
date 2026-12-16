import Proofs.Discv5NodesRecordARM64Select
import Proofs.Discv5NodesRecordReturn

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (continuation offset_in read32_agrees stack savedBytes write_bytes_preserves_read)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure ReturnLoad (l : Layout) (s : State) : Prop where
  code : ∀ a, (callerCode s).Contains a → Outside l a

structure Retained (l : Layout) (s u : State) : Prop where
  cells : ∀ a, Outside l a → u.mem.cells a = (spilled s).cells a
  perm : ∀ a, u.mem.perm a = s.mem.perm a

variable {l : Layout} {s u : State}

theorem Retained.image (keep : Retained l s u) (h : HeaderEntry l s) (loan : ReturnLoad l s) :
    ImageLoaded s.pc u.mem := by
  intro i
  obtain ⟨align,exec,encoded⟩ := h.save.callerImage i
  refine ⟨align,?_,?_⟩
  · rw [Memory.canExec,same_grant keep.perm]
    exact exec
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    have inside : (callerCode s).Contains (sitePC s.pc i + BitVec.ofNat 64 j) := by
      rw [sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
      apply offset_in h.save.callerCodeValid
      change 4*i.val+j < 476
      have := i.isLt
      omega
    exact (keep.cells _ (loan.code _ inside)).trans (spilled_cells h.save (OnAddNode.opposite h.save.stackSeparate _ inside))

theorem resume_exit (v : l.Valid) (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (keep : Retained l s u) (pc : u.pc = sitePC s.pc 112) (live : u.status = .Running)
    (sp : u.sp = l.childSP) :
    ∃ t, Replay s.pc (continuation s) u (finishTrace s) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = u.mem ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = u.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine u := by
  have saved (a : Address) (hit : (stack s).Contains a) : u.mem.cells a = (spilled s).cells a :=
    keep.cells a (.saved v (by rw [← saved_region h]; exact hit))
  have readable (a : Address) (hit : (stack s).Contains a) : u.mem.canRead a 1 = true := by
    have eq : u.mem.canRead a 1 = (spilled s).canRead a 1 := by
      apply ENREndpoint.ARM64.canRead_same
      intro k hk
      rw [show k = 0 by omega,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
      exact saved a hit
    rw [eq]
    rw [saved_region h] at hit
    exact write_bytes_preserves_read s.mem (stack s).base a (savedBytes s 6) 1 (h.read a ((Layout.stack_partition v).1.2 a hit))
  have words := saved_after h.save (keep.image h loan) saved readable
  apply finish h.save
  refine ⟨pc,live,words,?_⟩
  rw [sp,privateSP,saved_region h,Layout.childSP,Layout.saved,h.target]; rfl

end Discv5.NodesRecord.ARM64
