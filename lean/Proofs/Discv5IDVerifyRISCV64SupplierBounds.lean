import Proofs.Discv5IDVerifyRISCV64SupplierFamily

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.Secp256k1 Crypto.Secp256k1.Verify Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.X25519.Invert.RISCV64 (Op)
set_option maxHeartbeats 24000000
set_option maxRecDepth 80000

def imageOffset (r : Image) : Nat := ((images 0).address r).toNat

def fetchRegion (base : Addr) (r : Image) : Region :=
  ⟨(images base).address r, byteLength ((images base).bytes r) + 2⟩

set_option linter.unusedSimpArgs false in
theorem image_address (base : Addr) (r : Image) :
    (images base).address r = base + BitVec.ofNat 64 (imageOffset r) := by
  rcases r with _ | (_ | (_ | _ | _) | _) | (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals
    simp only [images, program, liftBase, LiftX.RISCV64.imagesAt, LiftX.RISCV64.fieldBase,
      LiftX.RISCV64.powerBase, PointMul.RISCV64.imagesAt, PointMul.RISCV64.addBase,
      PointMul.RISCV64.doubleBase, PointAdd.RISCV64.Routine.address, PointDouble.RISCV64.Routine.address,
      PointAffine.RISCV64.imagesAt, PointAffine.RISCV64.powerBase, ModPow.RISCV64.imagesAt,
      BitVec.add_assoc]
    first | rfl | exact (BitVec.add_zero _).symm

theorem image_fits (base : Addr) (r : Image) :
    imageOffset r + (fetchRegion base r).bytes ≤ 6072 ∧ imageOffset r % 2 = 0 := by
  change imageOffset r + (fetchRegion 0 r).bytes ≤ 6072 ∧ _
  rcases r with _ | (_ | (_ | _ | _) | _) | (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
  all_goals decide +kernel

theorem code_within {base : Addr} (extent : (Region.mk base 6536).Valid) (r : Image)
    (i : Nat) (fits : i < (fetchRegion base r).bytes) :
    (Region.mk base 6536).Contains ((images base).address r + BitVec.ofNat 64 i) := by
  have region := (image_fits base r).1
  rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ extent _ (by change _ < 6536; omega)

theorem fetch_inside {base : Addr} {t : CPU} {r : Image} {op : Op}
    (extent : (Region.mk base 6536).Valid) (fetched : (images base).fetch r t = some op) :
    (Region.mk base 6536).Contains t.pc := by
  unfold Images.fetch at fetched
  obtain ⟨decodedOp, decoded, _⟩ := Option.bind_eq_some_iff.mp fetched
  let offset := (t.pc - (images base).address r).toNat
  have limit := (images base).decode_extent decoded
  have pc : t.pc = (images base).address r + BitVec.ofNat 64 offset := (address_reconstruct _ _).symm
  rw [pc]
  apply code_within extent
  change offset < byteLength ((images base).bytes r) + 2
  change offset + decodedOp.width ≤ _ at limit
  omega

end Discv5.IDVerify.Supplier.RISCV64
