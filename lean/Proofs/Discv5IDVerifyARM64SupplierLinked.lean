import Proofs.Discv5IDVerifyARM64SupplierFetch
import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionReplay

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Secp256k1
open Crypto.Secp256k1.Verify.ARM64 (Call Interleaved program destination liftBase leafImage borrowScope)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 28000
set_option maxHeartbeats 3600000

inductive Image where
  | wrapper
  | lift (routine : LiftX.ARM64.Image)
  | product (routine : PointMul.ARM64.Image)
  | inverse (routine : PointAffine.ARM64.Image)
  | scalar (site : Fin 8)

def images (base : BitVec 64) : Image → Program
  | .wrapper => program base ()
  | .lift r => LiftX.ARM64.imageAt (liftBase base) r
  | .product r => PointMul.ARM64.imageAt (base + destination .multiply) r
  | .inverse r => PointAffine.ARM64.imageAt (base + destination .affine) r
  | .scalar j => leafImage base j

variable {base : BitVec 64} {s t : State} {scope : BorrowScope}
  {tick : Nat} {events : List InstructionObservation}

private theorem include_run {α : Type} {code : α → Program}
    (run : LinkedSchedule code (stationary scope) tick s events t)
    (embed : α → Image) (same : ∀ r, images base (embed r) = code r)
    (live : t.status = .Running) :
    LinkedExecution (images base) s events t := by
  induction run with
  | nil => exact .nil _ live
  | @step k x y op routine rest allowed running site fetched _ _ _ ih =>
    exact .step (routine := embed routine) allowed running
      (by rw [same]; exact site) (by rw [same]; exact fetched) (ih live)

/-- Preserve the supplier's program lookup and memory fetch at every
    instruction, including transfers to shared point-add code. -/
theorem flatten (run : Interleaved base (stationary scope) tick s events t)
    (live : t.status = .Running) :
    LinkedExecution (images base) s events t := by
  induction run with
  | empty => exact .nil _ live
  | parent h => exact include_run h (fun _ => .wrapper) (fun _ => rfl) live
  | product h => exact include_run h .product (fun _ => rfl) live
  | lift h => exact include_run h .lift (fun _ => rfl) live
  | combine h => exact include_run h (fun r => .product (.add r)) (fun _ => rfl) live
  | inverse h => exact include_run h .inverse (fun _ => rfl) live
  | @field j _ _ _ _ h => exact include_run h (fun _ => .scalar j) (fun _ => rfl) live
  | join _ _ ih jh =>
    have tail := jh live
    exact (ih tail.first_running).append tail

theorem linked {c : Call base} {out}
    (h : c.Execution (stationary (borrowScope base c.cpu)) events out) :
    LinkedExecution (images base) c.cpu events out.cpu :=
  flatten h.2.1 h.2.2.1.1.live

end Discv5.IDVerify.Supplier.ARM64
