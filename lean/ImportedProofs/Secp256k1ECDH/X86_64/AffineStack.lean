import ImportedProofs.Secp256k1ECDH.X86_64.AffineCall
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice frame_base_end)
open Secp256k1PointAffine.X86_64 (callStack callInput callOutput callImage fieldRecord exponentRecord callReturn)
open Crypto.X86_64 (read64_write64)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

structure AffineStack (s t : Cpu) : Prop where
  scratch : callStack t = regionSlice (stack s) 608 304
  input : callInput t = regionSlice (stack s) 1016 96
  output : callOutput t = regionSlice (stack s) 1144 64
  link : callReturn t = regionSlice (stack s) 912 8
  available : 304 ≤ (t.regs.get .rsp).toNat
  aligned : (t.regs.get .rsp).toNat % 16 = 8
  continuation : t.mem.readSize .q (t.regs.get .rsp) = s.rip + 0xd2#64
  image : callImage t = regionSlice (linked s) 0x1c00 0x798
  field : fieldRecord t = regionSlice (linked s) 0x2228 72
  exponent : exponentRecord t = regionSlice (linked s) 0x2378 32

theorem affine_stack {s u v t : Cpu} {a : Authority} {p} (h : Entry s a) (result : Product s u v p)
    (call : AffineCall s.rip v t) : AffineStack s t := by
  have sp : t.regs.get .rsp = s.regs.get .rsp - 352#64 := by
    rw [call.stack, result.sp, BitVec.sub_sub]; rfl
  have size : 352 ≤ (s.regs.get .rsp).toNat := by have := h.room; omega
  have top : (t.regs.get .rsp).toNat + 352 = (s.regs.get .rsp).toNat := by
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
  · unfold callReturn
    rw [sp, stack, stackRegion_slice _ _ _ _ (by decide)]
  · have := h.room
    omega
  · have := h.alignment
    omega
  · rw [call.memory, call.stack, read64_write64]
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

end Discv5.Imported.Secp256k1ECDH.X86_64
