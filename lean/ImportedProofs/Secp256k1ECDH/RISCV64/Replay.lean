import ImportedProofs.Secp256k1ECDH.RISCV64.Arguments
import ImportedProofs.Secp256k1PointMul.RISCV64.Replay
import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Secp256k1PointAffine.RISCV64.Replay

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)

/-- The linked decoder handles the core paths. The publication ORI uses the
extended decoder and the wrapper Sail User execution. -/
inductive Image where
  | wrapper
  | lift (routine : Secp256k1LiftX.RISCV64.Routine)
  | mul (part : Secp256k1PointMul.RISCV64.Image)
  | affine (part : Secp256k1PointAffine.RISCV64.Image)

def liftBase (base : Addr) := base + BitVec.ofNat 64 liftOffset
def liftImages (base : Addr) := Secp256k1LiftX.RISCV64.images (base + BitVec.ofNat 64 liftOffset)
def mulImages (base : Addr) := Secp256k1PointMul.RISCV64.familyAt (mulBase base)
def affineImages (base : Addr) := Secp256k1PointAffine.RISCV64.familyAt (base + BitVec.ofNat 64 affineOffset)

def images (base : Addr) : Images Image where
  bytes
    | .wrapper => instructions.take 20
    | .lift routine => (liftImages base).bytes routine
    | .mul part => (mulImages base).bytes part
    | .affine part => (affineImages base).bytes part
  address
    | .wrapper => base
    | .lift routine => (liftImages base).address routine
    | .mul part => (mulImages base).address part
    | .affine part => (affineImages base).address part
  decoder
    | .wrapper => Secp256k1PointMul.RISCV64.decodeChunk
    | .lift routine => (liftImages base).decoder routine
    | .mul part => (mulImages base).decoder part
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

theorem mul_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (mulImages base) s events t) : Replay (images base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step _ _ r _ _ fetched data _ ih =>
    exact Replay.step (images := images base) (r := .mul r) fetched data ih

theorem loaded_mul {base : Addr} {m : Memory} (h : Loaded (images base) m) :
    Loaded (mulImages base) m :=
  ⟨fun r => h.bytes (.mul r), fun r => h.readOnly (.mul r)⟩

set_option maxRecDepth 18000
open Secp256k1PublicKey.RISCV64 (Op)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def liftJump : Op := .core (.core (aesCall 0x16cc))

theorem lift_decoding : decodeAt liftCall = some liftJump := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem lift_branch (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 liftCall) :
    CallEffect s (liftJump.step s) (liftBase base) (base + 0x28#64) := by
  have model : liftJump.step s = { s.put 1 (base + 0x28#64) with pc := liftBase base } := by
    change (aesCall (0x16cc#64)).step s = _
    rw [aes_call_effect, pc]
    simp [liftBase, liftCall, liftOffset, BitVec.add_assoc]
  rw [model]
  constructor <;> simp (config := {decide := true}) [CPU.reg, CPU.put]

end Discv5.Imported.Secp256k1ECDH.RISCV64
