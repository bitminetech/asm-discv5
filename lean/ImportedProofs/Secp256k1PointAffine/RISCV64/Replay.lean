import ImportedProofs.Secp256k1PointAffine.RISCV64.Entry
import Proofs.P256ModPow.RISCVReplay

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations)

inductive Image where
  | wrapper | exponentiate | multiply

def powBase (base : Addr) : Addr := base + BitVec.ofNat 64 exponentiateOffset

def mulBase (base : Addr) : Addr := base + BitVec.ofNat 64 multiplyOffset

def familyAt (base : Addr) : Images Image where
  bytes
    | .wrapper => instructions
    | .exponentiate => (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)).bytes .power
    | .multiply => (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)).bytes .multiply
  address
    | .wrapper => base
    | .exponentiate => (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)).address .power
    | .multiply => (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)).address .multiply
  decoder
    | .wrapper => decodeChunk
    | .exponentiate => (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)).decoder .power
    | .multiply => (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)).decoder .multiply

theorem multiply_address (base : Addr) : (familyAt base).address .multiply = mulBase base := by
  change powBase base + BitVec.ofNat 64 Crypto.P256.ModPow.RISCV64.multiplierOffset = _
  unfold powBase mulBase
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 17000 in

theorem lift_child {base : Addr} {s t : CPU} {events : List (List Access)}
    (exec : Replay (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)) s events t) :
    Replay (familyAt base) s events t := by
  induction exec with
  | nil => exact .nil _
  | @step s t img op events fetched grants _ ih =>
    cases img
    · exact Replay.step (images := familyAt base) (r := .exponentiate) fetched grants ih
    · exact Replay.step (images := familyAt base) (r := .multiply) fetched grants ih

set_option maxRecDepth 17000 in

theorem Loaded.child {base : Addr} {m : Crypto.RISCV64.Memory} (loaded : Loaded (familyAt base) m) :
    Loaded (Crypto.P256.ModPow.RISCV64.imagesAt (powBase base)) m where
  bytes r := by cases r; exact loaded.bytes .exponentiate; exact loaded.bytes .multiply
  readOnly r := by cases r; exact loaded.readOnly .exponentiate; exact loaded.readOnly .multiply

theorem entry_checked {base : Addr} : checkFragment (familyAt base) .wrapper 0 (entry ++ [powerCall]) = true := by
  change checkFragment (familyAt 0) .wrapper 0 (entry ++ [powerCall]) = true
  decide +kernel

theorem leave_checked {base : Addr} : checkFragment (familyAt base) .wrapper 0x7e leave = true := by
  change checkFragment (familyAt 0) .wrapper 0x7e leave = true
  decide +kernel

theorem plain_grants (ops : List Op) (s : CPU) (plain : ∀ op ∈ ops, ∀ now : CPU, (op.accesses now).drop 1 = []) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => exact trivial
  | cons op rest ih =>
    refine ⟨?_, ih _ (fun i hit now => plain i (List.mem_cons_of_mem _ hit) now)⟩
    rw [plain op List.mem_cons_self s]
    rfl

end Discv5.Imported.Secp256k1PointAffine.RISCV64
