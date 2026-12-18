import ImportedProofs.Secp256k1ECDH.RISCV64.MulPoint
import ImportedProofs.Secp256k1PublicKey.RISCV64.MultiplyView

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice frame_base_end)
open Secp256k1PointMul.RISCV64 (privateBytes destination scalar)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure MulStack (s t : CPU) : Prop where
  scratch : Secp256k1PointMul.RISCV64.stack t = regionSlice (stack s) 0 992
  input : Secp256k1PointMul.RISCV64.source t = regionSlice (stack s) 1024 96
  key : scalar t = regionSlice (stack s) 992 32
  output : Secp256k1PointMul.RISCV64.destination t = regionSlice (stack s) 1120 96
  available : privateBytes ≤ (t.reg 2).toNat
  aligned : (t.reg 2).toNat % 16 = 0
  continuation : t.reg 1 = s.pc + 0x1cc#64

theorem mul_stack {s u t : CPU} (h : Entry s) (state : Validated s u)
    (call : MulCall s.pc u t) : MulStack s t := by
  have sp : t.reg 2 = s.reg 2 - 400#64 := by
    rw [call.stack, state.sp]
  have size : 400 ≤ (s.reg 2).toNat := by have := h.room; omega
  have top : (t.reg 2).toNat + 400 = (s.reg 2).toNat := by
    rw [sp]
    exact frame_base_end _ _ size
  constructor
  · unfold Secp256k1PointMul.RISCV64.stack stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    simp only [privateBytes, BitVec.sub_sub]
    rfl
  · unfold Secp256k1PointMul.RISCV64.source
    rw [call.source, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · unfold scalar
    rw [call.scalar, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
  · unfold Secp256k1PointMul.RISCV64.destination
    rw [call.output, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · change 992 ≤ _
    have := h.room
    omega
  · have := h.aligned
    omega
  · exact call.link

theorem stack_aligned {s : CPU} (h : Entry s) (off len : Nat) (even : off % 8 = 0) :
    (regionSlice (stack s) off len).base.toNat % 8 = 0 := by
  have top : (stack s).base.toNat + 1392 = (s.reg 2).toNat := frame_base_end _ _ h.room
  have := h.aligned
  change ((stack s).base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
