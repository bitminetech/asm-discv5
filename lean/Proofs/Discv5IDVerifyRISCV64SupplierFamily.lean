import Proofs.Secp256k1Verify.RISCVEqual

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.Secp256k1 Crypto.Secp256k1.Verify Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

inductive Image where
  | main
  | lift (child : LiftX.RISCV64.Image)
  | multiply (child : PointMul.RISCV64.Image)
  | affine (child : PointAffine.RISCV64.Image)

def images (base : Addr) : Images Image where
  bytes
    | .main => (program base).bytes ()
    | .lift child => (LiftX.RISCV64.imagesAt (liftBase base)).bytes child
    | .multiply child => (PointMul.RISCV64.imagesAt (base + destination .multiply)).bytes child
    | .affine child => (PointAffine.RISCV64.imagesAt (base + destination .affine)).bytes child
  address
    | .main => (program base).address ()
    | .lift child => (LiftX.RISCV64.imagesAt (liftBase base)).address child
    | .multiply child => (PointMul.RISCV64.imagesAt (base + destination .multiply)).address child
    | .affine child => (PointAffine.RISCV64.imagesAt (base + destination .affine)).address child
  decoder
    | .main => (program base).decoder ()
    | .lift child => (LiftX.RISCV64.imagesAt (liftBase base)).decoder child
    | .multiply child => (PointMul.RISCV64.imagesAt (base + destination .multiply)).decoder child
    | .affine child => (PointAffine.RISCV64.imagesAt (base + destination .affine)).decoder child

variable {base : Addr} {s t : CPU} {events : List (List Access)}

theorem images_loaded (h : Loaded (images base) s.mem) : ImagesLoaded base s where
  lift := ⟨fun r => h.bytes (.lift r), fun r => h.readOnly (.lift r)⟩
  parent := ⟨fun _ => h.bytes (.main), fun _ => h.readOnly (.main)⟩
  product := ⟨fun r => h.bytes (.multiply r), fun r => h.readOnly (.multiply r)⟩
  inverse := ⟨fun r => h.bytes (.affine r), fun r => h.readOnly (.affine r)⟩

theorem embed_main (path : Replay (program base) s events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .main) fetched data ih

theorem embed_lift (path : Replay (LiftX.RISCV64.imagesAt (liftBase base)) s events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .lift r) fetched data ih

theorem embed_multiply (path : Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) s events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .multiply r) fetched data ih

theorem embed_affine (path : Replay (PointAffine.RISCV64.imagesAt (base + destination .affine)) s events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .affine r) fetched data ih

end Discv5.IDVerify.Supplier.RISCV64
