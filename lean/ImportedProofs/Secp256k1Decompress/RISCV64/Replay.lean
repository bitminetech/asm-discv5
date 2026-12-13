import ImportedProofs.Secp256k1Decompress.RISCV64.Arguments
import ImportedProofs.Secp256k1Decompress.RISCV64.UserStep
import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Secp256k1PointAffine.RISCV64.Replay

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (run)

inductive Image where
  | decompress
  | lift (routine : Secp256k1LiftX.RISCV64.Routine)
  | affine (part : Secp256k1PointAffine.RISCV64.Image)

def liftImages (base : Addr) := Secp256k1LiftX.RISCV64.images (base + 0x1960#64)
def affineImages (base : Addr) := Secp256k1PointAffine.RISCV64.familyAt (base + 0x2220#64)

def images (base : Addr) : Images Image where
  bytes
    | .decompress => instructions
    | .lift routine => (liftImages base).bytes routine
    | .affine part => (affineImages base).bytes part
  address
    | .decompress => base
    | .lift routine => (liftImages base).address routine
    | .affine part => (affineImages base).address part
  decoder
    | .decompress => decodeChunk
    | .lift routine => (liftImages base).decoder routine
    | .affine part => (affineImages base).decoder part

theorem lift_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (liftImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .lift r) fetched data ih

theorem affine_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (affineImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .affine r) fetched data ih

theorem loaded_lift {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (liftImages base) m :=
  ⟨fun r => h.bytes (.lift r), fun r => h.readOnly (.lift r)⟩

theorem loaded_affine {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (affineImages base) m :=
  ⟨fun r => h.bytes (.affine r), fun r => h.readOnly (.affine r)⟩

theorem loaded_wrapper {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (wrapperImage base) m :=
  ⟨fun _ => h.bytes .decompress, fun _ => h.readOnly .decompress⟩

theorem wrapper_replay {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment (images base) .decompress off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : Loaded (images base) s.mem) (code : CodeGrants instructions base s)
    (grants : DataGrants ops s) :
    Replay (images base) s (observations ops s) (run ops s) :=
  fragment_replay checked pc loaded code grants

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem wrapper_paths (base : Addr) :
    checkFragment (images base) .decompress 0 enterFrame = true ∧
    checkFragment (images base) .decompress 28 (moveArguments ++ [liftCall]) = true ∧
    checkFragment (images base) .decompress 0x28 [reject] = true ∧
    checkFragment (images base) .decompress 0x2c (affineArguments ++ [affineCall]) = true ∧
    checkFragment (images base) .decompress 0x246 leaveFrame = true := by
  change checkFragment (images 0) .decompress 0 enterFrame = true ∧
    checkFragment (images 0) .decompress 28 (moveArguments ++ [liftCall]) = true ∧
    checkFragment (images 0) .decompress 0x28 [reject] = true ∧
    checkFragment (images 0) .decompress 0x2c (affineArguments ++ [affineCall]) = true ∧
    checkFragment (images 0) .decompress 0x246 leaveFrame = true
  decide +kernel

end Discv5.Imported.Secp256k1Decompress.RISCV64
