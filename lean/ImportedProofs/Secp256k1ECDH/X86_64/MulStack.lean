import ImportedProofs.Secp256k1ECDH.X86_64.MulPoint
import ImportedProofs.Secp256k1PointMul.X86_64.Callable

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (read64_write64)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice frame_base_end)
open Secp256k1PointMul.X86_64 (privateBytes destination scalar source)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure MulStack (s t : Cpu) : Prop where
  scratch : Secp256k1PointMul.X86_64.stack t = regionSlice (stack s) 0 912
  input : Secp256k1PointMul.X86_64.source t = regionSlice (stack s) 920 96
  key : scalar t = regionSlice (stack s) 1112 32
  output : destination t = regionSlice (stack s) 1016 96
  link : Secp256k1PointMul.X86_64.link t = regionSlice (stack s) 912 8
  available : privateBytes ≤ (t.regs.get .rsp).toNat
  aligned : (t.regs.get .rsp).toNat % 16 = 8
  continuation : t.mem.readSize .q (t.regs.get .rsp) = s.rip + 0xc0#64

theorem mul_stack {s u t : Cpu} {a : Authority} (h : Entry s a) (state : Validated s u)
    (call : MulCall s.rip u t) : MulStack s t := by
  have sp : t.regs.get .rsp = s.regs.get .rsp - 352#64 := by
    rw [call.stack, state.sp, BitVec.sub_sub]; rfl
  have size : 352 ≤ (s.regs.get .rsp).toNat := by have := h.room; omega
  have top : (t.regs.get .rsp).toNat + 352 = (s.regs.get .rsp).toNat := by
    rw [sp]
    exact frame_base_end _ _ size
  constructor
  · unfold Secp256k1PointMul.X86_64.stack stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    simp only [privateBytes, BitVec.sub_sub]
    rfl
  · unfold Secp256k1PointMul.X86_64.source
    rw [call.source, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
  · unfold scalar
    rw [call.scalar, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · unfold destination
    rw [call.output, state.sp, stack, stackRegion_slice _ _ _ _ (by decide)]
    congr 1; bv_omega
  · unfold Secp256k1PointMul.X86_64.link
    rw [sp, stack, stackRegion_slice _ _ _ _ (by decide)]
  · change 912 ≤ _
    have := h.room
    omega
  · have := h.alignment
    omega
  · rw [call.memory, call.stack, read64_write64]

theorem stack_aligned {s : Cpu} {a : Authority} (h : Entry s a) (off len : Nat) (even : off % 8 = 0) :
    (regionSlice (stack s) off len).base.toNat % 8 = 0 := by
  have top : (stack s).base.toNat + 1264 = (s.regs.get .rsp).toNat := frame_base_end _ _ h.room
  have := h.alignment
  change ((stack s).base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Discv5.Imported.Secp256k1ECDH.X86_64
