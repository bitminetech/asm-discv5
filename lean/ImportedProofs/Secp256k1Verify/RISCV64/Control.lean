import ImportedProofs.Secp256k1Verify.RISCV64.Admission
import ImportedProofs.Secp256k1Verify.RISCV64.UserLinkedStep
import Proofs.X25519Invert.RISCV64Platform

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)

def imageOffset (r : Image) : Nat := ((images 0).address r).toNat

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem image_address (base : Addr) (r : Image) :
    (images base).address r = base + BitVec.ofNat 64 (imageOffset r) := by
  cases r with
  | verify => exact (BitVec.add_zero _).symm
  | lift routine =>
    change base + 0x750#64 + BitVec.ofNat 64 routine.offset = _
    rw [BitVec.add_assoc]
    cases routine <;> rfl
  | multiply part =>
    cases part with
    | wrapper => rfl
    | add i =>
      cases i with
      | wrapper =>
        change base + 0xa20#64 + BitVec.ofNat 64 Secp256k1PointMul.RISCV64.addOffset = _
        rw [BitVec.add_assoc]
        rfl
      | child op =>
        simp only [images, multiplyImages, Secp256k1PointMul.RISCV64.familyAt,
          Secp256k1PointMul.RISCV64.addBase, Secp256k1PointAdd.RISCV64.familyAt,
          Secp256k1PointAdd.RISCV64.imageAddress, BitVec.add_assoc]
        cases op <;> rfl
    | double i =>
      cases i with
      | wrapper =>
        change base + 0xa20#64 + BitVec.ofNat 64 Secp256k1PointMul.RISCV64.doubleOffset = _
        rw [BitVec.add_assoc]
        rfl
      | child op =>
        simp only [images, multiplyImages, Secp256k1PointMul.RISCV64.familyAt,
          Secp256k1PointMul.RISCV64.doubleBase, Secp256k1PointDouble.RISCV64.familyAt,
          Secp256k1PointDouble.RISCV64.imageAddress, BitVec.add_assoc]
        cases op <;> rfl
  | add part =>
    cases part with
    | wrapper => rfl
    | child op =>
      simp only [images, addImages, Secp256k1PointAdd.RISCV64.familyAt,
        Secp256k1PointAdd.RISCV64.imageAddress, BitVec.add_assoc]
      cases op <;> rfl
  | affine part =>
    cases part
    · rfl
    · change base + 0x1010#64 + 0xa0#64 = _
      rw [BitVec.add_assoc]
      rfl
    · change (affineImages base).address .multiply = _
      rw [affineImages, Secp256k1PointAffine.RISCV64.multiply_address,
        Secp256k1PointAffine.RISCV64.mulBase, BitVec.add_assoc]
      rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem image_fits (base : Addr) (r : Image) :
    imageOffset r + (fetchRegion base r).bytes ≤ 0x1988 := by
  change imageOffset r + (fetchRegion 0 r).bytes ≤ 0x1988
  cases r with
  | verify => decide +kernel
  | lift routine => cases routine <;> decide +kernel
  | multiply part =>
    cases part with
    | wrapper => decide +kernel
    | add i => cases i with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
    | double i => cases i with
      | wrapper => decide +kernel
      | child op => cases op <;> decide +kernel
  | add part =>
    cases part with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | affine part => cases part <;> decide +kernel

theorem Entry.code_within {s : CPU} (h : Entry s) (r : Image) (i : Nat)
    (fits : i < (fetchRegion s.pc r).bytes) :
    (linked s).Contains ((images s.pc).address r + BitVec.ofNat 64 i) := by
  have region := image_fits s.pc r
  rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ h.imageRead.extent _ (by change _ < 0x1988; omega)

theorem Entry.fetch_inside {s t : CPU} {r : Image} {op : Op} (h : Entry s)
    (fetched : (images s.pc).fetch r t = some op) : (linked s).Contains t.pc := by
  unfold Images.fetch at fetched
  obtain ⟨decodedOp, decoded, _⟩ := Option.bind_eq_some_iff.mp fetched
  let offset := (t.pc - (images s.pc).address r).toNat
  have limit := (images s.pc).decode_extent decoded
  have pc : t.pc = (images s.pc).address r + BitVec.ofNat 64 offset := (address_reconstruct _ _).symm
  rw [pc]
  apply h.code_within
  change offset < byteLength ((images s.pc).bytes r) + 2
  change offset + decodedOp.width ≤ _ at limit
  omega

private theorem decoded_of_fetch {base : Addr} {s : CPU} {r : Image} {op : Op}
    (code : Loaded (images base) s.mem) (fetched : (images base).fetch r s = some op) :
    (images base).decode r (s.pc - (images base).address r).toNat = some op := by
  let off := (s.pc - (images base).address r).toNat
  cases decoded : (images base).decode r off with
  | none =>
    change ((images base).decode r off).bind _ = some op at fetched
    simp [decoded] at fetched
  | some expected =>
    have pc : s.pc = (images base).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    exact (Images.fetch_loaded code pc (BitVec.isLt _) decoded).symm.trans fetched

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem preserves_platform (base : Addr) (r : Image) (reg : Reg)
    (reserved : reg = 3#5 ∨ reg = 4#5) :
    ((images base).bytes r).all (fun data => match (images base).decoder r data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true := by
  change ((images 0).bytes r).all (fun data => match (images 0).decoder r data with
      | none => true
      | some op => decide (op.registerTarget ≠ some reg)) = true
  rcases reserved with rfl | rfl <;> cases r <;> (try rename_i part; cases part) <;>
    (try rename_i child; cases child) <;> (try rename_i op; cases op) <;> decide +kernel

theorem platform_registers {base : Addr} {s t : CPU} {events : List (List Access)}
    (replay : Replay (images base) s events t) (code : Loaded (images base) s.mem)
    (reg : Reg) (reserved : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg := by
  induction replay with
  | nil => rfl
  | @step s t r op tail fetched safe _ ih =>
    obtain ⟨site⟩ := (images base).decoded_bytes (decoded_of_fetch code fetched)
    have member : site.bytes ∈ (images base).bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
      (List.mem_append_right _ List.mem_cons_self)
    have tested := List.all_eq_true.mp (preserves_platform base r reg reserved) site.bytes member
    change (match (images base).decoder r site.bytes with
      | none => true
      | some value => decide (value.registerTarget ≠ some reg)) = true at tested
    rw [site.decoded] at tested
    exact (ih (code.after_step safe)).trans (op.keeps_register s reg (of_decide_eq_true tested))

end Discv5.Imported.Secp256k1Verify.RISCV64
