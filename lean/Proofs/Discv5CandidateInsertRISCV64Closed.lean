import Equal.Discv5ByteEqualRISCV64
import Equal.Discv5CandidateFindRISCV64
import Equal.Discv5CloserRISCV64
import Equal.Discv5CopyRISCV64
import Proofs.Discv5CandidateInsertRISCV64Native

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)

theorem checked_callees : Checked :=
  ⟨RISCV64.discv5_equal.equal, RISCV64.discv5_candidate_find.equal,
   RISCV64.discv5_closer.equal, RISCV64.discv5_copy.equal⟩

theorem checked_native_progress {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ n final, NativeRun (link s) s n final ∧ final.regs.get? .PC = some (link s) ∧
      n ≤ 26000 ∧ (∀ u k, NativeRun (link s) s k u → k ≤ 26000 ∧
        ∃ remaining, NativeRun (link s) u remaining final ∧ k + remaining = n) ∧
      (∀ u k, NativeRun (link s) s k u → k < n → ∃ v, NativeStep u v) :=
  native_bounded_progress entry checked_callees

theorem checked_native_reference {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ trace final, Replay base (link s) s trace final ∧ trace.length ≤ 26000 ∧
      final.regs.get? .PC = some (link s) ∧ Frame p s final ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      final.regs.get? .x10 = some (if (result p s).1 then 1 else 0) ∧ active p s final = (result p s).2 :=
  native_reference_bounded entry checked_callees

end Discv5.CandidateInsert.RISCV64
