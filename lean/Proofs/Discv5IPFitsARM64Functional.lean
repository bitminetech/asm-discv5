import Proofs.Discv5IPFitsARM64Run
import Equal.Discv5IPLANARM64
import Equal.Discv5PrefixEqualARM64

namespace Discv5.IPFits.ARM64

open Arm64

/-- The linked caller returns its pure policy result with the nonvolatile ABI frame and
the ordinary memory outside its private stack frame intact. -/
theorem checked_run {initial : State} (entry : Entry initial) :
    ∃ final trace, VerifiedRun initial final trace ∧
      (∀ p, ¬(stack initial).Contains p → final.mem.cells p = initial.mem.cells p) ∧
      (∀ p, final.mem.perm p = initial.mem.perm p) := by
  obtain ⟨final, trace, run⟩ := verified_run
    (lan := _root_.ARM64.discv5_ip_lan.equal)
    (pre := _root_.ARM64.discv5_prefix_equal.equal) entry
  refine ⟨final, trace, run, ?_, ?_⟩
  · intro p outside
    rw [run.restored.memory]
    apply stack_prefix_outside entry _ outside
    rw [Discv5.Bucket.ARM64.saved_length]
    decide
  · intro p
    rw [run.restored.memory]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _

/-- Every modeled run that reaches the caller's continuation is the bounded checked run. -/
theorem checked_return {initial final : State} {trace : List Access} (entry : Entry initial)
    (exec : NativeReplay initial.pc (returnPC initial) initial trace final)
    (returned : final.pc = returnPC initial) : VerifiedRun initial final trace := by
  obtain ⟨checked, observed, evidence, _⟩ := checked_run entry
  obtain ⟨stateEq, traceEq⟩ := exec.unique returned evidence.replay.erase evidence.restored.returnPC
  rwa [stateEq, traceEq]

end Discv5.IPFits.ARM64
