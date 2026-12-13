import ImportedProofs.Secp256k1Verify.X86_64.PointLocals
import ImportedProofs.Secp256k1Verify.X86_64.LiftReturn

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Secp256k1PointDouble (montgomeryPoint prime prime_positive)
open Secp256k1PointAdd (affine)
open Secp256k1PointAdd.X86_64 (pointAt ValueAt)
open Secp256k1LiftX (liftX ProjectivePoint)
open Secp256k1LiftX.X86_64 (outputPoint)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 10000

theorem LiftReturned.localPoint {s t : Cpu} {a : Authority} (ret : LiftReturned s t) (h : Entry s a)
    {p : ProjectivePoint} (key : liftX (inputTag s) (inputX s) = some p) :
    LocalPoint s t 0 ∧
      affine (pointAt t.mem (pointSlot s 0 96).base) = some ((p.x : Secp256k1PointDouble.FieldElement),
        (p.y : Secp256k1PointDouble.FieldElement)) := by
  let m := Secp256k1LiftX.montgomeryPoint p
  have output := ret.value
  rw [key] at output
  change (if t.regs.get .rax = 0 then some (outputPoint (liftState s) t) else none) = some m at output
  have coords : outputPoint (liftState s) t = m := by
    split at output
    · exact Option.some.inj output
    · contradiction
  have address : (liftState s).regs.get .rdi = (pointSlot s 0 96).base := by
    rw [(lift_arguments s h.live (h.near 0x470 (by decide))).work, point_slot_base]
    exact (BitVec.add_zero _).symm
  have x : ValueAt t.mem (pointSlot s 0 96).base = m.x := by
    rw [value_at, ← address, ← coords]
    rfl
  have y : ValueAt t.mem ((pointSlot s 0 96).base + 32#64) = m.y := by
    rw [value_at, ← address, ← coords]
    rfl
  have z : ValueAt t.mem ((pointSlot s 0 96).base + 64#64) = m.z := by
    rw [value_at, ← address, ← coords]
    rfl
  have found : pointAt t.mem (pointSlot s 0 96).base = montgomeryPoint m.x m.y m.z := by
    unfold pointAt
    rw [x,y,z]
  have math := lift_valid key
  refine ⟨⟨⟨?_,?_,?_⟩,found.symm ▸ math.1⟩, ?_⟩
  · change ValueAt t.mem (pointSlot s 0 96).base < prime
    rw [x]; exact Nat.mod_lt _ prime_positive
  · change ValueAt t.mem ((pointSlot s 0 96).base + 32#64) < prime
    rw [y]; exact Nat.mod_lt _ prime_positive
  · change ValueAt t.mem ((pointSlot s 0 96).base + 64#64) < prime
    rw [z]; exact Nat.mod_lt _ prime_positive
  · rw [found]
    exact math.2

end Discv5.Imported.Secp256k1Verify.X86_64
