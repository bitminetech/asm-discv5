import ImportedProofs.Secp256k1Verify.RISCV64.CallSiteReplay
import ImportedProofs.Secp256k1Verify.RISCV64.Control
import ImportedProofs.Secp256k1PointMul.RISCV64.Geometry
import ImportedProofs.Secp256k1PointAffine.RISCV64.Wrapper

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def pointSlot (s : CPU) (offset bytes : Nat) : Region := regionSlice (stack s) (992 + offset) bytes

theorem point_slot_base (s : CPU) (offset bytes : Nat) :
    (pointSlot s offset bytes).base = (s.reg 2 - 944#64) + BitVec.ofNat 64 offset := by
  unfold pointSlot regionSlice stack Crypto.HMACSHA256.stackRegion
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

private theorem point_slot_eq (s : CPU) (offset bytes : Nat) :
    (⟨(s.reg 2 - 944#64) + BitVec.ofNat 64 offset, bytes⟩ : Region) = pointSlot s offset bytes :=
  congrArg (fun p => (⟨p, bytes⟩ : Region)) (point_slot_base s offset bytes).symm

structure PointMulRegions (site : Site) (s out : CPU) : Prop where
  stack : Secp256k1PointMul.RISCV64.stack out = regionSlice (RISCV64.stack s) 0 992
  point : Secp256k1PointMul.RISCV64.source out = pointSlot s site.other 96
  scalar : Secp256k1PointMul.RISCV64.scalar out = pointSlot s site.operand 32
  result : Secp256k1PointMul.RISCV64.destination out = pointSlot s site.destination 96

theorem Site.point_mul_regions {s u out : CPU} (site : Site) (kind : site.child = .scalar)
    (sp : u.reg 2 = s.reg 2 - 944#64) (call : CallOperands site s.pc u out) :
    PointMulRegions site s out := by
  have height := call.stack.trans sp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Secp256k1PointMul.RISCV64.stack Secp256k1PointMul.RISCV64.privateBytes
    change (Crypto.HMACSHA256.stackRegion (out.reg 2) 992) = _
    rw [height, stack, stackRegion_slice _ _ _ _ (by decide)]
    unfold Crypto.HMACSHA256.stackRegion
    simp only [BitVec.sub_sub]
    rfl
  · unfold Secp256k1PointMul.RISCV64.source
    rw [call.second, kind, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointMul.RISCV64.scalar
    rw [call.first, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointMul.RISCV64.destination
    rw [call.destination, sp]
    exact point_slot_eq _ _ _

structure PointAddRegions (s out : CPU) : Prop where
  stack : Secp256k1PointAdd.RISCV64.stack out = regionSlice (RISCV64.stack s) 400 592
  source : ∀ i : Secp256k1PointAdd.RISCV64.Input,
    Secp256k1PointAdd.RISCV64.source out i = pointSlot s (192 + i.offset) 96
  result : Secp256k1PointAdd.RISCV64.destination out = pointSlot s 384 96

theorem point_add_regions {s u out : CPU} (sp : u.reg 2 = s.reg 2 - 944#64)
    (call : CallOperands .sum s.pc u out) : PointAddRegions s out := by
  refine ⟨?_, ?_, ?_⟩
  · change (Crypto.HMACSHA256.stackRegion (out.reg 2) 592) = _
    rw [call.stack, sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    simp only [Crypto.HMACSHA256.stackRegion, BitVec.sub_sub]
    rfl
  · intro i
    cases i
    · change (⟨out.reg 11, 96⟩ : Region) = pointSlot s 192 96
      rw [call.first, sp]
      exact point_slot_eq _ _ _
    · change (⟨out.reg 12, 96⟩ : Region) = pointSlot s 288 96
      rw [show out.reg 12 = u.reg 2 + 288#64 from call.second, sp]
      exact point_slot_eq _ _ _
  · unfold Secp256k1PointAdd.RISCV64.destination
    rw [call.destination, sp]
    exact point_slot_eq _ _ _

structure PointAffineRegions (s out : CPU) : Prop where
  stack : Secp256k1PointAffine.RISCV64.callStack out = regionSlice (RISCV64.stack s) 608 384
  source : Secp256k1PointAffine.RISCV64.callInput out = pointSlot s 384 96
  result : Secp256k1PointAffine.RISCV64.callOutput out = pointSlot s 480 64
  image : Secp256k1PointAffine.RISCV64.callImage out = regionSlice (linked s) 0x1010 0x918

theorem point_affine_regions {s u out : CPU} (sp : u.reg 2 = s.reg 2 - 944#64)
    (call : CallOperands .normalize s.pc u out) : PointAffineRegions s out := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Secp256k1PointAffine.RISCV64.callStack
    rw [call.stack, sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    simp only [Crypto.HMACSHA256.stackRegion, BitVec.sub_sub]
    rfl
  · unfold Secp256k1PointAffine.RISCV64.callInput
    rw [call.first, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointAffine.RISCV64.callOutput
    rw [call.destination, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointAffine.RISCV64.callImage linked regionSlice
    rw [call.pc]
    rfl

end Discv5.Imported.Secp256k1Verify.RISCV64
