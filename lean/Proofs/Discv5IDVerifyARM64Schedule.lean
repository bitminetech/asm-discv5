import Proofs.Discv5IDVerifyARM64Complete
import Proofs.Discv5IDVerifyARM64Interleave
import ImportedProofs.Discv5MessageDecrypt.ARM64.Schedule

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Imported
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.Hash.ARM64 (ScheduledPath)

theorem CallerEntry.completeScheduled {layout : LinkLayout} {s : State} (entry : CallerEntry layout s)
    (digest : DigestLinked layout s) (verifier : VerifyLinked layout s)
    (env : BorrowEnvironment (callScope layout s) (fun _ => True)) (tick : Nat) :
    ∃ serial out events, Completed s serial ∧
      ScheduledPath (program s.pc layout) env tick s events out ∧
      CPUProjection serial = CPUProjection out ∧
      SameCellsOn (callScope layout s).protected serial.mem out.mem ∧
      events.length ≤ 818 + 5 + hashInstructionBound + (5 + Secp256k1Verify.ARM64.instructionBound) + 10 ∧
      ∀ e ∈ events, CallAccess (callScope layout s) (observedAccessEvent e) := by
  obtain ⟨serial, ⟨events, path, bound, grants⟩, done⟩ := entry.completeBounded digest verifier
  obtain ⟨out, actual, regs, cells⟩ := path.scheduled done.live grants env tick s rfl (fun _ _ => rfl)
  exact ⟨serial, out, events, done, actual, regs, cells, bound, grants⟩

end Discv5.IDVerify.ARM64
