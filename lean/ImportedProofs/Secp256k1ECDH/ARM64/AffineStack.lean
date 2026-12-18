import ImportedProofs.Secp256k1ECDH.ARM64.AffineCall
import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperEntry

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice frame_base_end)
open Secp256k1PointAffine.ARM64 (callStack callInput callOutput callImage fieldRecord exponentRecord)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

structure AffineStack (s t : State) : Prop where
  scratch : callStack t = regionSlice (stack s) 608 320
  input : callInput t = regionSlice (stack s) 1056 96
  output : callOutput t = regionSlice (stack s) 1152 64
  available : 320 ≤ (t.sp).toNat
  aligned : (t.sp).toNat % 16 = 0
  continuation : t.readReg64 .lr = s.pc + 0xb0#64
  image : callImage t = regionSlice (linked s) 0x1370 0x738
  field : fieldRecord t = regionSlice (linked s) 0x1938 72
  exponent : exponentRecord t = regionSlice (linked s) 0x1a88 32

theorem affine_stack {s u v t : State} {p} (h : Entry s) (result : Product s u v p)
    (call : AffineCall s.pc v t) : AffineStack s t := by
  have sp : t.sp = s.sp - 384#64 := by
    rw [call.stack, result.sp]
  have size : 384 ≤ (s.sp).toNat := by have := h.stackSize; omega
  have top : (t.sp).toNat + 384 = (s.sp).toNat := by
    rw [sp]
    exact frame_base_end _ _ size
  constructor
  · unfold callStack stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    simp only [stackRegion, BitVec.sub_sub]
    rfl
  · unfold callInput
    rw [call.source, result.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · unfold callOutput
    rw [call.output, result.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · have := h.stackSize
    omega
  · have := h.stackAligned
    omega
  · exact call.link
  · unfold callImage
    rw [call.pc]
    rfl
  · unfold fieldRecord callImage
    rw [call.pc]
    unfold regionSlice linked affineBase
    rw [BitVec.add_assoc]
    rfl
  · unfold exponentRecord callImage
    rw [call.pc]
    unfold regionSlice linked affineBase
    rw [BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1ECDH.ARM64
