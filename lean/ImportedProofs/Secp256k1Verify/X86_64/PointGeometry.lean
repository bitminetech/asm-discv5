import ImportedProofs.Secp256k1Verify.X86_64.CallSiteReplay
import ImportedProofs.Secp256k1PointMul.X86_64.Geometry
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def pointSlot (s : Cpu) (offset bytes : Nat) : Region := regionSlice (stack s) (920 + offset) bytes

theorem point_slot_base (s : Cpu) (offset bytes : Nat) :
    (pointSlot s offset bytes).base = (s.regs.get .rsp - 888#64) + BitVec.ofNat 64 offset := by
  unfold pointSlot regionSlice stack Crypto.HMACSHA256.stackRegion
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

private theorem point_slot_eq (s : Cpu) (offset bytes : Nat) :
    (⟨(s.regs.get .rsp - 888#64) + BitVec.ofNat 64 offset, bytes⟩ : Region) = pointSlot s offset bytes :=
  congrArg (fun p => (⟨p, bytes⟩ : Region)) (point_slot_base s offset bytes).symm

private theorem child_stack (s : Cpu) {out : Cpu}
    (sp : out.regs.get .rsp = s.regs.get .rsp - 896#64) (bytes offset : Nat)
    (part : offset + bytes = 912) :
    Crypto.HMACSHA256.stackRegion (out.regs.get .rsp) bytes = regionSlice (stack s) offset bytes := by
  unfold stack
  rw [stackRegion_slice _ _ _ _ (by omega), sp]
  unfold Crypto.HMACSHA256.stackRegion
  rw [BitVec.sub_sub, show 1808 - offset = 896 + bytes by omega, BitVec.ofNat_add]

structure PointMulRegions (site : Site) (s out : Cpu) : Prop where
  stack : Secp256k1PointMul.X86_64.stack out = regionSlice (X86_64.stack s) 0 912
  link : Secp256k1PointMul.X86_64.link out = regionSlice (X86_64.stack s) 912 8
  point : Secp256k1PointMul.X86_64.source out = pointSlot s site.other 96
  scalar : Secp256k1PointMul.X86_64.scalar out = pointSlot s site.operand 32
  result : Secp256k1PointMul.X86_64.destination out = pointSlot s site.destination 96

theorem Site.point_mul_regions {s u e out : Cpu} (site : Site) (kind : site.child = .scalar)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (call : Prepared site s.rip u e)
    (childSP : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (regs : ∀ r, r ≠ .rsp → out.regs.get r = e.regs.get r) :
    PointMulRegions site s out := by
  refine ⟨child_stack s childSP 912 0 rfl, ?_, ?_, ?_, ?_⟩
  · unfold Secp256k1PointMul.X86_64.link stack
    rw [childSP, stackRegion_slice _ _ _ _ (by decide)]
  · unfold Secp256k1PointMul.X86_64.source
    rw [regs .rdx (by decide), call.second, kind, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointMul.X86_64.scalar
    rw [regs .rsi (by decide), call.first, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointMul.X86_64.destination
    rw [regs .rdi (by decide), call.destination, sp]
    exact point_slot_eq _ _ _

structure PointAddRegions (s out : Cpu) : Prop where
  stack : Secp256k1PointAdd.X86_64.stack out = regionSlice (X86_64.stack s) 352 560
  link : Secp256k1PointAdd.X86_64.link out = regionSlice (X86_64.stack s) 912 8
  source : ∀ i : Secp256k1PointAdd.X86_64.Input,
    Secp256k1PointAdd.X86_64.source out i = pointSlot s (192 + i.offset) 96
  result : Secp256k1PointAdd.X86_64.destination out = pointSlot s 384 96

theorem point_add_regions {s u e out : Cpu} (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (call : Prepared .sum s.rip u e) (childSP : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (regs : ∀ r, r ≠ .rsp → out.regs.get r = e.regs.get r) : PointAddRegions s out := by
  refine ⟨child_stack s childSP 560 352 rfl, ?_, ?_, ?_⟩
  · unfold Secp256k1PointAdd.X86_64.link stack
    rw [childSP, stackRegion_slice _ _ _ _ (by decide)]
  · intro i
    cases i
    · change (⟨out.regs.get .rsi, 96⟩ : Region) = pointSlot s 192 96
      rw [regs .rsi (by decide), call.first, sp]
      exact point_slot_eq _ _ _
    · change (⟨out.regs.get .rdx, 96⟩ : Region) = pointSlot s 288 96
      rw [regs .rdx (by decide), show e.regs.get .rdx = u.regs.get .rsp + 288#64 from call.second, sp]
      exact point_slot_eq _ _ _
  · unfold Secp256k1PointAdd.X86_64.destination
    rw [regs .rdi (by decide), call.destination, sp]
    exact point_slot_eq _ _ _

structure PointAffineRegions (s out : Cpu) : Prop where
  stack : Secp256k1PointAffine.X86_64.callStack out = regionSlice (X86_64.stack s) 608 304
  link : Secp256k1PointAffine.X86_64.callReturn out = regionSlice (X86_64.stack s) 912 8
  source : Secp256k1PointAffine.X86_64.callInput out = pointSlot s 384 96
  result : Secp256k1PointAffine.X86_64.callOutput out = pointSlot s 480 64
  image : Secp256k1PointAffine.X86_64.callImage out = regionSlice (linked s) 0x11a0 0x798

theorem point_affine_regions {s u e out : Cpu} (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (call : Prepared .normalize s.rip u e) (childSP : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (pc : out.rip = s.rip + 0x11a0#64)
    (regs : ∀ r, r ≠ .rsp → out.regs.get r = e.regs.get r) : PointAffineRegions s out := by
  refine ⟨child_stack s childSP 304 608 rfl, ?_, ?_, ?_, ?_⟩
  · unfold Secp256k1PointAffine.X86_64.callReturn stack
    rw [childSP, stackRegion_slice _ _ _ _ (by decide)]
  · unfold Secp256k1PointAffine.X86_64.callInput
    rw [regs .rsi (by decide), call.first, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointAffine.X86_64.callOutput
    rw [regs .rdi (by decide), call.destination, sp]
    exact point_slot_eq _ _ _
  · unfold Secp256k1PointAffine.X86_64.callImage linked regionSlice
    rw [pc]

end Discv5.Imported.Secp256k1Verify.X86_64
