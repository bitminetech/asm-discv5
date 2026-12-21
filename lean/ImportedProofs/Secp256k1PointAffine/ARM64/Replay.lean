import ImportedProofs.Secp256k1PointAffine.ARM64.Code
import Proofs.P256ModPow.ARMEqual
import Proofs.P256ModPow.ARMInvocation

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


inductive Image where
  | affine | exponentiate | multiply

def powBase (base : Word) := base + BitVec.ofNat 64 exponentiateOffset

def images (base : Word) : Image → Arm64.Program
  | .affine => affineImage base
  | .exponentiate => Crypto.P256.ModPow.ARM64.imageAt (powBase base) .exponentiate
  | .multiply => Crypto.P256.ModPow.ARM64.imageAt (powBase base) .multiply

theorem multiply_base (base : Word) :
    Crypto.P256.ModPow.ARM64.multiplyBase (powBase base) = base + BitVec.ofNat 64 multiplyOffset := by
  unfold Crypto.P256.ModPow.ARM64.multiplyBase powBase
  rw [BitVec.add_assoc]
  rfl

private def embedPow : Crypto.P256.ModPow.ARM64.Image → Image
  | .exponentiate => .exponentiate
  | .multiply => .multiply

theorem pow_replay {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.P256.ModPow.ARM64.imageAt (powBase base)) s events out) :
    LinkedExecution (images base) s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op routine events allowed live opcode fetched rest ih =>
    exact .step (routine := embedPow routine) allowed live
      (show (images base (embedPow routine)).fetch s.pc = some op by cases routine <;> exact opcode)
      (show (images base (embedPow routine)).fetchMem s.mem s.pc = some op by cases routine <;> exact fetched) ih

theorem entry_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = base) (loaded : (affineImage base).CodeLoaded s.mem)
    (live : (runDecoded entry s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents entry s) (runDecoded entry s) := by
  have atEntry : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, run⟩ := fragment_replay entry_checked atEntry loaded live
  rw [← run.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .affine) run (checkStraightLine_permitted entry_checked)

theorem exit_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 160#64) (loaded : (affineImage base).CodeLoaded s.mem)
    (live : (runDecoded exit s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents exit s) (runDecoded exit s) := by
  obtain ⟨events, run⟩ := fragment_replay exit_checked pc loaded live
  rw [← run.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .affine) run (checkStraightLine_permitted exit_checked)

theorem ProductSite.prepare_replay (site : ProductSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (loaded : (affineImage base).CodeLoaded s.mem)
    (live : (runDecoded site.prepare s).status = .Running) :
    LinkedExecution (images base) s (decodedEvents site.prepare s) (runDecoded site.prepare s) := by
  obtain ⟨events, run⟩ := fragment_replay site.prepare_checked pc loaded live
  rw [← run.decoded_events]
  exact replay_linked (imageAt := images base) (routine := .affine) run (checkStraightLine_permitted site.prepare_checked)

set_option maxHeartbeats 2000000 in
private theorem branch_replay {base displacement : Word} {off : Nat} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt affineImage off = some (.bl displacement))
    (loaded : (affineImage base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation (.bl displacement) s]
      (execute (.bl displacement) s) := by
  have index : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have fetched : (affineImage base).fetch s.pc = some (.bl displacement) := by
    change ((affineImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  have actual := loaded_fetch_of_fetch loaded fetched
  exact .step (imageAt := images base) (routine := .affine) (.call displacement) live fetched actual (.nil _ live)

theorem exponentiate_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 76#64) (loaded : (affineImage base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation exponentiateCall s]
      (execute exponentiateCall s) :=
  branch_replay pc (by decide) exponentiate_checked loaded live

theorem ProductSite.call_replay (site : ProductSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (site.offset + 16)) (loaded : (affineImage base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation site.call s] (execute site.call s) :=
  branch_replay pc (by cases site <;> decide) site.call_checked loaded live

end Discv5.Imported.Secp256k1PointAffine.ARM64
