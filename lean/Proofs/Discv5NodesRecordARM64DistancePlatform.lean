import Proofs.Discv5NodesRecordARM64DistanceLoan
import Proofs.Discv5NodesRecordARM64Requested

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline

theorem distance_platform {s t : State} (kept : LogDistance.ARM64.Preserves s t)
    (same : t.mem = s.mem) : scanFrame t = scanFrame s := by
  unfold scanFrame
  have sp := congrArg State.sp kept.ambient
  have extra := congrArg NodeFind.ARM64.keptMachine kept.ambient
  change t.sp = s.sp at sp
  change NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s at extra
  rw [same,sp,extra]
  simp only [Prod.mk.injEq,true_and,and_true]
  exact ⟨kept.registers 18 (by decide) (by decide) (by decide) (by decide) (by decide),
    kept.registers 20 (by decide) (by decide) (by decide) (by decide) (by decide),
    kept.registers 21 (by decide) (by decide) (by decide) (by decide) (by decide),
    kept.registers 22 (by decide) (by decide) (by decide) (by decide) (by decide),
    kept.registers 28 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Discv5.NodesRecord.ARM64
