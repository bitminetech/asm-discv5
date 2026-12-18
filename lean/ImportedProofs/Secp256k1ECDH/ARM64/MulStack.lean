import ImportedProofs.Secp256k1ECDH.ARM64.MulPoint
import ImportedProofs.Secp256k1PublicKey.ARM64.MulAdmission

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice frame_base_end)
open Secp256k1PointMul.ARM64 (privateBytes destination scalar source)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure MulStack (s t : State) : Prop where
  scratch : Secp256k1PointMul.ARM64.stack t = regionSlice (stack s) 0 928
  input : Secp256k1PointMul.ARM64.source t = regionSlice (stack s) 960 96
  key : scalar t = regionSlice (stack s) 928 32
  output : destination t = regionSlice (stack s) 1056 96
  available : privateBytes ≤ (t.sp).toNat
  aligned : (t.sp).toNat % 16 = 0
  continuation : t.readReg64 .lr = s.pc + 0xa4#64

theorem mul_stack {s u t : State} (h : Entry s) (state : Validated s u)
    (call : MulCall s.pc u t) : MulStack s t := by
  have sp : t.sp = s.sp - 384#64 := by
    rw [call.stack, state.sp]
  have size : 384 ≤ (s.sp).toNat := by have := h.stackSize; omega
  have top : (t.sp).toNat + 384 = (s.sp).toNat := by
    rw [sp]
    exact frame_base_end _ _ size
  constructor
  · unfold Secp256k1PointMul.ARM64.stack stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    simp only [privateBytes, stackRegion, BitVec.sub_sub]
    rfl
  · unfold Secp256k1PointMul.ARM64.source
    rw [call.source, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · unfold scalar
    rw [call.scalar, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
  · unfold destination
    rw [call.output, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · change 928 ≤ _
    have := h.stackSize
    omega
  · have := h.stackAligned
    omega
  · exact call.link

theorem stack_aligned {s : State} (h : Entry s) (off len : Nat) (even : off % 8 = 0) :
    (regionSlice (stack s) off len).base.toNat % 8 = 0 := by
  have top : (stack s).base.toNat + 1312 = (s.sp).toNat := frame_base_end _ _ h.stackSize
  have := h.stackAligned
  change ((stack s).base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Discv5.Imported.Secp256k1ECDH.ARM64
