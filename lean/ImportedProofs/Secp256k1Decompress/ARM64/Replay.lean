import ImportedProofs.Secp256k1Decompress.ARM64.Entry
import ImportedProofs.Secp256k1LiftX.ARM64.FirstReturn
import ImportedProofs.Secp256k1PointAffine.ARM64.Replay

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

abbrev Word := BitVec 64
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

inductive Routine
  | decompress
  | lift (program : Secp256k1LiftX.ARM64.Routine)
  | affine (program : Secp256k1PointAffine.ARM64.Image)

def images (base : Word) : Routine → Arm64.Program
  | .decompress => image base
  | .lift routine => Secp256k1LiftX.ARM64.images (base + BitVec.ofNat 64 liftOffset) routine
  | .affine routine => Secp256k1PointAffine.ARM64.images (base + BitVec.ofNat 64 affineOffset) routine

theorem lift_replay {base : Word} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1LiftX.ARM64.images (base + BitVec.ofNat 64 liftOffset)) s events out) :
    LinkedExecution (images base) s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op r events allowed live site fetched rest ih =>
    exact .step (imageAt := images base) (routine := .lift r) allowed live site fetched ih

theorem affine_replay {base : Word} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (Secp256k1PointAffine.ARM64.images (base + BitVec.ofNat 64 affineOffset)) s events out) :
    LinkedExecution (images base) s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op r events allowed live site fetched rest ih =>
    exact .step (imageAt := images base) (routine := .affine r) allowed live site fetched ih

theorem fragment {base : Word} {s : State} {offset : Nat} {ops : List Instr}
    (checked : checkStraightLine image offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (loaded : (image base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded live
  rw [← run.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .decompress) run
    (checkStraightLine_permitted checked)

theorem one_step {base : Word} {s : State} {offset : Nat} {op : Instr}
    (allowed : Operation op) (checked : decodeAt image offset = some op) (bound : offset < 2 ^ 64)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (liveAfter : (execute op s).status = .Running) :
    LinkedExecution (images base) s [instructionObservation op s] (execute op s) := by
  have index : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have fetched : (image base).fetch s.pc = some op := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  exact .step (imageAt := images base) (routine := .decompress) allowed live fetched (loaded_fetch_of_fetch loaded fetched)
    (.nil _ liveAfter)

theorem rejectGate_pure : PureOperation rejectGate where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [reject_step]; split <;> rfl
  projects := by
    intro s
    rw [reject_step, reject_step, projection_read64, projection_pc]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [reject_step]; split <;> cases s <;> rfl

theorem rejectGate_replay {base : Word} {s : State}
    (pc : s.pc = base + 0x34#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation rejectGate s] (execute rejectGate s) := by
  apply one_step (.pure rejectGate_pure) rejectGate_checked (by decide) pc loaded live
  rw [reject_step]
  split <;> exact live

end Discv5.Imported.Secp256k1Decompress.ARM64
