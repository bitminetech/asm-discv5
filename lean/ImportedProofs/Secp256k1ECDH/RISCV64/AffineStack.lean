import ImportedProofs.Secp256k1ECDH.RISCV64.AffineCall
import ImportedProofs.Secp256k1PointAffine.RISCV64.Wrapper

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice frame_base_end)
open Secp256k1PointAffine.RISCV64 (callStack callInput callOutput callImage fieldRecord exponentRecord)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

structure AffineStack (s t : CPU) : Prop where
  scratch : callStack t = regionSlice (stack s) 608 384
  input : callInput t = regionSlice (stack s) 1120 96
  output : callOutput t = regionSlice (stack s) 1216 64
  available : 384 ≤ (t.reg 2).toNat
  aligned : (t.reg 2).toNat % 16 = 0
  continuation : t.reg 1 = s.pc + 0x1d4#64
  image : callImage t = regionSlice (linked s) 0x1fb0 0x918
  field : fieldRecord t = regionSlice (linked s) 0x2758 72
  exponent : exponentRecord t = regionSlice (linked s) 0x28a8 32

theorem affine_stack {s u v t : CPU} {p} (h : Entry s) (result : Product s u v p)
    (call : AffineCall s.pc v t) : AffineStack s t := by
  have sp : t.reg 2 = s.reg 2 - 400#64 := by
    rw [call.stack, result.sp]
  have size : 400 ≤ (s.reg 2).toNat := by have := h.room; omega
  have top : (t.reg 2).toNat + 400 = (s.reg 2).toNat := by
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
  · have := h.room
    omega
  · have := h.aligned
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

end Discv5.Imported.Secp256k1ECDH.RISCV64
