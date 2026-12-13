import ImportedProofs.Secp256k1LiftX.RISCV64.Call
import Proofs.P256PointLoad.RISCVFieldEffect

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.RISCV64 (Operands FieldEffect fieldCode fieldRun field_effect)

theorem CallSite.replay (site : CallSite) {base : Addr} {s : CPU} (grants : Grants base s)
    (pc : s.pc = base + BitVec.ofNat 64 site.startOffset) :
    Replay (images base) s (observations site.code s) (run site.code s) := by
  apply grants.replay (site.code_checked base) pc
  cases site <;> repeat' constructor

def fieldRoutine : FieldOp → Routine
  | .mul => .multiply
  | .add => .add
  | .sub => .subtract

def nativeFieldCode (op : FieldOp) : List Op := (fieldCode op).map .core

private theorem checkFragment_independent (base : Addr) (r : Routine) (off : Nat) (ops : List Op) :
    checkFragment (images base) r off ops = checkFragment (images 0) r off ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons op tail ih =>
    rw [checkFragment, checkFragment, ih]
    rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem field_checked (base : Addr) (op : FieldOp) :
    checkFragment (images base) (fieldRoutine op) 0 (nativeFieldCode op) = true := by
  rw [checkFragment_independent]
  cases op <;> decide +kernel

private theorem aes_execution (code : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    run (code.map .core) s = Crypto.P256.ModAdd.RISCV64.execute code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (tail.map .core) (op.step s) = Crypto.P256.ModAdd.RISCV64.execute tail (op.step s)
    exact ih (op.step s)

theorem field_replay {base : Addr} {s : CPU} (op : FieldOp)
    (entry : s.pc = (images base).address (fieldRoutine op))
    (loaded : Loaded (images base) s.mem)
    (code : CodeGrants ((images base).bytes (fieldRoutine op)) ((images base).address (fieldRoutine op)) s)
    (data : DataGrants (nativeFieldCode op) s)
    (args : Operands op s) :
    ∃ words, Replay (images base) s (observations (nativeFieldCode op) s) (fieldRun op s) ∧
      FieldEffect op s (fieldRun op s) words := by
  obtain ⟨words, value⟩ := field_effect op s args
  have executed : run (nativeFieldCode op) s = fieldRun op s := aes_execution _ _
  rw [← executed]
  refine ⟨words, fragment_replay (field_checked base op) ?_ loaded code data, ?_⟩
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry
  · rw [executed]
    exact value

theorem lift_power_replay {base : Addr} {s t : CPU} {events : List (List Access)}
    (proof : Replay (Crypto.P256.ModPow.RISCV64.imagesAt ((images base).address .power)) s events t) :
    Replay (images base) s events t := by
  induction proof with
  | nil => exact .nil _
  | @step before after r op trace fetched allowed later ih =>
    cases r
    · exact Replay.step (images := images base) (r := Routine.power) fetched allowed ih
    · have decoded : (images base).fetch .multiply before = some op := by
        unfold Images.fetch
        rw [← power_uses_multiply]
        exact fetched
      exact Replay.step (images := images base) (r := Routine.multiply) decoded allowed ih

end Discv5.Imported.Secp256k1LiftX.RISCV64
