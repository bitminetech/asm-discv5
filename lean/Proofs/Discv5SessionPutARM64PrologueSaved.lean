import Proofs.Discv5SessionPutARM64Args
import Proofs.Discv5SessionPutARM64SavedTransfer
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem prologue_saved_original {initial v : State}
    (sp : v.sp = (Discv5.Bucket.ARM64.stack initial).base)
    (words : ∀ k < 6,
        v.mem.read64 (Discv5.Bucket.ARM64.slot (Discv5.Bucket.ARM64.stack initial).base (2*k)) =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder k).1 ∧
        v.mem.read64 (Discv5.Bucket.ARM64.slot (Discv5.Bucket.ARM64.stack initial).base (2*k+1)) =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder k).2) : SavedOriginal v initial := by
  have w0 := words 0 (by decide)
  have w1 := words 1 (by decide)
  have w2 := words 2 (by decide)
  have w3 := words 3 (by decide)
  have w4 := words 4 (by decide)
  have w5 := words 5 (by decide)
  simp [Discv5.Bucket.ARM64.slot,Discv5.Bucket.ARM64.saveOrder] at w0 w1 w2 w3 w4 w5
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sp]; simp [Discv5.Bucket.ARM64.stack]; bv_omega
  all_goals rw [sp]
  · exact w0.1
  · exact w0.2
  · exact w1.1
  · exact w1.2
  · exact w2.1
  · exact w2.2
  · exact w3.1
  · exact w3.2
  · exact w4.1
  · exact w4.2
  · exact w5.1
  · exact w5.2
end Discv5.SessionPut.ARM64
