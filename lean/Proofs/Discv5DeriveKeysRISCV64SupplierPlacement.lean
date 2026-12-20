import Proofs.Discv5DeriveKeysRISCV64SupplierSerial

namespace Discv5.DeriveKeys.Supplier.RISCV64
open Crypto.Secp256k1.ECDH.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

def linked (s : CPU) : Region := ⟨s.pc, 0x28e8⟩

private theorem bounds (i : Image) :
    (codeRegion 0 i).base.toNat + (codeRegion 0 i).bytes ≤ 0x28e8 := by
  cases i with
  | main => decide +kernel
  | lift j => cases j with
    | field op => cases op <;> decide +kernel
    | _ => decide +kernel
  | multiply j => cases j with
    | main => decide +kernel
    | add k | double k => cases k with
      | parent => decide +kernel
      | field op => cases op <;> decide +kernel
  | affine j => cases j with
    | wrapper => decide +kernel
    | leaf k => cases k <;> decide +kernel

private theorem relocate (base : Addr) (i : Image) :
    codeRegion base i = ⟨base + (codeRegion 0 i).base, (codeRegion 0 i).bytes⟩ := by
  have shift (d : Addr) : base + d = base + (0#64 + d) := by rw [BitVec.zero_add]
  have shift2 (d e : Addr) : base + d + e = base + (0#64 + d + e) := by
    rw [BitVec.zero_add, BitVec.add_assoc]
  have shift3 (d e f : Addr) : base + d + e + f = base + (0#64 + d + e + f) := by
    simp only [BitVec.add_assoc, BitVec.zero_add]
  unfold codeRegion
  refine congrArg₂ Region.mk ?_ ?_
  · cases i with
    | main => exact (BitVec.add_zero base).symm
    | lift j => cases j with
      | wrapper => apply shift
      | power => apply shift2
      | field op => cases op <;> first | apply shift3 | apply shift2
    | multiply j => cases j with
      | main => apply shift
      | add k | double k => cases k with
        | parent => apply shift2
        | field op => apply shift3
    | affine j => cases j with
      | wrapper => apply shift
      | leaf k => cases k <;> first | apply shift3 | apply shift2
  · cases i <;> rfl

theorem routineBound_of_valid {s : CPU} (h : (linked s).Valid) (i : Image) :
    (codeRegion s.pc i).Valid ∧ ∀ p, (codeRegion s.pc i).Contains p → (linked s).Contains p := by
  have same : codeRegion s.pc i =
      regionSlice (linked s) (codeRegion 0 i).base.toNat (codeRegion 0 i).bytes := by
    unfold regionSlice linked
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact relocate s.pc i
  rw [same]
  exact ⟨regionSlice_valid _ _ _ h (bounds i), regionSlice_inside _ _ _ h (bounds i)⟩

end Discv5.DeriveKeys.Supplier.RISCV64
