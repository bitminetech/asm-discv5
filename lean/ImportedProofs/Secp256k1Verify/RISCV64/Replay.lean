import ImportedProofs.Secp256k1Verify.RISCV64.Arguments
import ImportedProofs.Secp256k1Verify.RISCV64.UserStep
import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Secp256k1PointAffine.RISCV64.Replay
import ImportedProofs.Secp256k1PointAdd.RISCV64.Replay
import ImportedProofs.Secp256k1PointMul.RISCV64.Replay

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (run)

inductive Image where
  | verify
  | lift (routine : Secp256k1LiftX.RISCV64.Routine)
  | multiply (part : Secp256k1PointMul.RISCV64.Image)
  | add (part : Secp256k1PointAdd.RISCV64.Image)
  | affine (part : Secp256k1PointAffine.RISCV64.Image)

def liftImages (base : Addr) := Secp256k1LiftX.RISCV64.images (base + 0x750#64)
def multiplyImages (base : Addr) := Secp256k1PointMul.RISCV64.familyAt (base + 0xa20#64)
def addImages (base : Addr) := Secp256k1PointAdd.RISCV64.familyAt (base + 0xb80#64)
def affineImages (base : Addr) := Secp256k1PointAffine.RISCV64.familyAt (base + 0x1010#64)

def images (base : Addr) : Images Image where
  bytes
    | .verify => instructions
    | .lift routine => (liftImages base).bytes routine
    | .multiply bit => (multiplyImages base).bytes bit
    | .add bit => (addImages base).bytes bit
    | .affine part => (affineImages base).bytes part
  address
    | .verify => base
    | .lift routine => (liftImages base).address routine
    | .multiply bit => (multiplyImages base).address bit
    | .add bit => (addImages base).address bit
    | .affine part => (affineImages base).address part
  decoder
    | .verify => decodeChunk
    | .lift routine => (liftImages base).decoder routine
    | .multiply bit => (multiplyImages base).decoder bit
    | .add bit => (addImages base).decoder bit
    | .affine part => (affineImages base).decoder part

theorem lift_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (liftImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .lift r) fetched data ih

theorem multiply_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (multiplyImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .multiply r) fetched data ih

theorem add_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (addImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .add r) fetched data ih

theorem affine_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (affineImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .affine r) fetched data ih

theorem loaded_lift {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (liftImages base) m :=
  ⟨fun r => h.bytes (.lift r), fun r => h.readOnly (.lift r)⟩

theorem loaded_multiply {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (multiplyImages base) m :=
  ⟨fun r => h.bytes (.multiply r), fun r => h.readOnly (.multiply r)⟩

theorem loaded_add {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (addImages base) m :=
  ⟨fun r => h.bytes (.add r), fun r => h.readOnly (.add r)⟩

theorem loaded_affine {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (affineImages base) m :=
  ⟨fun r => h.bytes (.affine r), fun r => h.readOnly (.affine r)⟩

theorem loaded_wrapper {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (wrapperImage base) m :=
  ⟨fun _ => h.bytes .verify, fun _ => h.readOnly .verify⟩

theorem wrapper_replay {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment (images base) .verify off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : Loaded (images base) s.mem) (code : CodeGrants instructions base s)
    (grants : DataGrants ops s) :
    Replay (images base) s (observations ops s) (run ops s) :=
  fragment_replay checked pc loaded code grants

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem wrapper_paths (base : Addr) :
    checkFragment (images base) .verify 0 enterFrame = true ∧
    checkFragment (images base) .verify 56 (moveArguments ++ [liftCall]) = true ∧
    checkFragment (images base) .verify 0x50 [reject] = true ∧
    checkFragment (images base) .verify 0x714 leaveFrame = true := by
  change checkFragment (images 0) .verify 0 enterFrame = true ∧
    checkFragment (images 0) .verify 56 (moveArguments ++ [liftCall]) = true ∧
    checkFragment (images 0) .verify 0x50 [reject] = true ∧
    checkFragment (images 0) .verify 0x714 leaveFrame = true
  decide +kernel

end Discv5.Imported.Secp256k1Verify.RISCV64
