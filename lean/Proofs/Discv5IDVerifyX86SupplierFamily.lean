import Proofs.Discv5IDVerifyX86SupplierBounds

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.Keccak256 (byteLength)

inductive Routine where
  | main (r : Unit)
  | lift (r : LiftX.X86_64.Image)
  | product (r : PointMul.X86_64.Image)
  | affine (r : PointAffine.X86_64.Image)

/-- Every dispatch carries the decoder, access observations and step
    semantics of its supplier routine, at its linked load address. -/
def fullFamily (base : Val) : Family Routine where
  bytes
    | .main r => (family base).bytes r
    | .lift r => (LiftX.X86_64.family (liftBase base)).bytes r
    | .product r => (PointMul.X86_64.family (base + destination .multiply)).bytes r
    | .affine r => (PointAffine.X86_64.family (base + destination .affine)).bytes r
  address
    | .main r => (family base).address r
    | .lift r => (LiftX.X86_64.family (liftBase base)).address r
    | .product r => (PointMul.X86_64.family (base + destination .multiply)).address r
    | .affine r => (PointAffine.X86_64.family (base + destination .affine)).address r
  decoder
    | .main r => (family base).decoder r
    | .lift r => (LiftX.X86_64.family (liftBase base)).decoder r
    | .product r => (PointMul.X86_64.family (base + destination .multiply)).decoder r
    | .affine r => (PointAffine.X86_64.family (base + destination .affine)).decoder r
  form
    | .main r => (family base).form r
    | .lift r => (LiftX.X86_64.family (liftBase base)).form r
    | .product r => (PointMul.X86_64.family (base + destination .multiply)).form r
    | .affine r => (PointAffine.X86_64.family (base + destination .affine)).form r
  observes
    | .main r => (family base).observes r
    | .lift r => (LiftX.X86_64.family (liftBase base)).observes r
    | .product r => (PointMul.X86_64.family (base + destination .multiply)).observes r
    | .affine r => (PointAffine.X86_64.family (base + destination .affine)).observes r
  observes_overlay := by
    intro r
    cases r with
    | main j => exact (family base).observes_overlay j
    | lift j => exact (LiftX.X86_64.family (liftBase base)).observes_overlay j
    | product j => exact (PointMul.X86_64.family (base + destination .multiply)).observes_overlay j
    | affine j => exact (PointAffine.X86_64.family (base + destination .affine)).observes_overlay j
  memory_effect := by
    intro r
    cases r with
    | main j => exact (family base).memory_effect (r := j)
    | lift j => exact (LiftX.X86_64.family (liftBase base)).memory_effect (r := j)
    | product j => exact (PointMul.X86_64.family (base + destination .multiply)).memory_effect (r := j)
    | affine j => exact (PointAffine.X86_64.family (base + destination .affine)).memory_effect (r := j)
  platform := by
    intro r
    cases r with
    | main j => exact (family base).platform (r := j)
    | lift j => exact (LiftX.X86_64.family (liftBase base)).platform (r := j)
    | product j => exact (PointMul.X86_64.family (base + destination .multiply)).platform (r := j)
    | affine j => exact (PointAffine.X86_64.family (base + destination .affine)).platform (r := j)

variable {base : Val} {a : Authority} {s t : Cpu} {ev : List Event}

abbrev Replay (base : Val) := LinkedReplay (fullFamily base)

theorem Replay.main (path : LinkedReplay (family base) a s ev t) :
    Replay base a s ev t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ _ live found form observed grants _ ih =>
    exact LinkedReplay.step (family := fullFamily base) (r := .main r) live found form observed grants ih


theorem Replay.lift (path : LinkedReplay (LiftX.X86_64.family (liftBase base)) a s ev t) :
    Replay base a s ev t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ _ live found form observed grants _ ih =>
    exact LinkedReplay.step (family := fullFamily base) (r := .lift r) live found form observed grants ih


theorem Replay.product (path : LinkedReplay (PointMul.X86_64.family (base + destination .multiply)) a s ev t) :
    Replay base a s ev t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ _ live found form observed grants _ ih =>
    exact LinkedReplay.step (family := fullFamily base) (r := .product r) live found form observed grants ih


theorem Replay.affine (path : LinkedReplay (PointAffine.X86_64.family (base + destination .affine)) a s ev t) :
    Replay base a s ev t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ _ live found form observed grants _ ih =>
    exact LinkedReplay.step (family := fullFamily base) (r := .affine r) live found form observed grants ih

theorem full_fits (base : Val) (r : Routine) : Fits base (fullFamily base) (fullFamily 0) r := by
  cases r with
  | main j => exact parent_fits base j
  | lift j => exact lift_fits base j
  | product j => exact mul_fits base j
  | affine j => exact inverse_fits base j

theorem full_inside (valid : (image base).Valid) (r : Routine) :
    Inside base ((fullFamily base).address r) (byteLength ((fullFamily base).bytes r)) :=
  (full_fits base r).inside_image valid

end Discv5.IDVerify.Supplier.X86_64
