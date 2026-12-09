import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64LinkedEvents

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

/-- Equality of the public policy, endpoint, arguments and inspected slots. -/
theorem public_result {p q : Placement} {s t : Machine} (same : PublicInputs p q s t) : result p s = result q t := by
  have listEq : (List.ofFn (fun i : Fin slots => slot p s i.val)) =
      List.ofFn (fun i : Fin slots => slot q t i.val) := by
    apply congrArg List.ofFn
    funext i
    exact same.slot i.val i.isLt
  unfold result
  rw [same.policy, same.candidate, same.bucket, same.excluded, listEq]

theorem public_completed_result {p q : Placement} {s t sf tf : Machine} {baseA baseB : Address} {traceA traceB : List Event}
    (ea : Entry p s baseA) (eb : Entry q t baseB) (same : PublicInputs p q s t)
    (ra : Replay baseA (returnPC s) s traceA sf) (rb : Replay baseB (returnPC t) t traceB tf)
    (ca : sf.regs.get? .PC = some (returnPC s)) (cb : tf.regs.get? .PC = some (returnPC t)) :
    sf.regs.get? .x10 = tf.regs.get? .x10 := by
  rw [(completed_exact ea ra ca).2.1, (completed_exact eb rb cb).2.1, public_result same]

end Discv5.IPFits.RISCV64
