import ImportedProofs.Secp256k1ECDH.RISCV64.PublicTrace

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 50000
set_option maxHeartbeats 9000000

def routine (base : Addr) (i : Image) : Region :=
  ⟨(images base).address i, byteLength ((images base).bytes i) + 2⟩

theorem bounds (i : Image) : (routine 0#64 i).base.toNat + (routine 0#64 i).bytes ≤ 0x28e8 := by
  cases i with
  | wrapper => decide +kernel
  | mul j =>
    cases j with
    | wrapper => decide +kernel
    | add j | double j =>
      cases j with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
  | affine j => cases j <;> decide +kernel
  | lift j => cases j <;> decide +kernel

theorem length_fixed (base : Addr) (i : Image) :
    (routine base i).bytes = (routine 0#64 i).bytes := by
  cases i with
  | wrapper => rfl
  | mul j =>
    cases j with
    | wrapper => rfl
    | add j | double j =>
      cases j with
      | wrapper => rfl
      | child op => cases op <;> rfl
  | affine j => cases j <;> rfl
  | lift j => cases j <;> rfl

end Discv5.Imported.Secp256k1ECDH.RISCV64
