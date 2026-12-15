import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyImage
import ImportedProofs.Discv5ENRDecode.RISCV64.ScratchCopy

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Verifier

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Discv5.Imported.Secp256k1Verify.RISCV64
  (Entry CallableEntry images scope stack fetchRegion LiftTable CurveConstants source hash signature destination)
variable {s u v : CPU} {base : Addr} {image : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}

open Discv5.IDVerify.RISCV64 (verifierRegion VerifierResident verifier_resident_after_frame)
open Crypto.HMACSHA256 (stackRegion)

structure Arguments (image : LinkedImage) (s u : CPU) : Prop where
  pc : u.pc = verifyAddress image
  link : u.reg 1 = resumePC image 986
  sp : u.reg 2 = frameBase s
  key : u.reg 10 = fieldPtr s 32
  digest : u.reg 11 = scratchPtr s 440
  sig : u.reg 12 = scratchPtr s 8
  result : u.reg 13 = scratchPtr s 472

theorem Arguments.stack_eq (h : Arguments image s u) :
    stack u = regionSlice (stackBuffer s) 0 1936 := by
  rw [stack, h.sp]
  simp [stackBuffer, stackRegion, regionSlice, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Arguments.stack_in (h : Arguments image s u) (b : Buffers s input size) :
    ∀ a, (stack u).Contains a → (stackBuffer s).Contains a := by
  rw [h.stack_eq]
  exact regionSlice_inside _ _ _ b.stack.valid (by change 0 + 1936 ≤ 2064; decide)

theorem Arguments.key_in (h : Arguments image s u) (b : Buffers s input size) :
    ∀ a, (source u).Contains a → (outputBuffer s).Contains a := by
  rw [source, h.key]
  exact b.field_inside (by decide)

theorem Arguments.dest_in (h : Arguments image s u) (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∀ a, (Discv5.Imported.Secp256k1Verify.RISCV64.destination u).Contains a →
      (scratchBuffer s size).Contains a := by
  rw [Discv5.Imported.Secp256k1Verify.RISCV64.destination, h.result]
  exact regionSlice_inside _ 472 8 b.scratch.valid (by change 472 + 8 ≤ size; omega)

theorem Arguments.admit (h : Arguments image s u) (b : Buffers s input size) (enough : 10240 ≤ size)
    (mapped : Mapped (verifyAddress image) s) (f : Frozen s u)
    (perm : SamePermission s u) (reads : KeepsReads s u) : CallableEntry u ∧ CurveConstants u := by
  have current : Mapped u.pc u := h.pc.symm ▸ mapped.after f perm
  have stackIn := h.stack_in b
  have srcIn := h.key_in b
  have destIn := h.dest_in b enough
  have room : 1936 ≤ (u.reg 2).toNat := by
    have fit := b.available
    rw [h.sp, frameBase, BitVec.toNat_sub_of_le (show (128#64).toNat ≤ (s.reg 2).toNat from Nat.le_trans (by decide) fit)]
    change 1936 ≤ (s.reg 2).toNat - 128
    omega
  have aligned := b.frame_aligned
  have valid : (stack u).Valid := by rw [h.stack_eq]; exact regionSlice_valid _ _ _ b.stack.valid (by change 0 + 1936 ≤ 2064; decide)
  have even : (stack u).base.toNat % 8 = 0 := by
    change (u.reg 2 - 1936#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le room, h.sp]
    change ((frameBase s).toNat - 1936) % 8 = 0
    omega
  have write (p) (prior : s.mem.canWrite p 1 = true) : u.mem.canWrite p 1 = true := by
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm] at prior ⊢
    rw [← perm]
    exact prior
  have digest (p : Addr) (hit : (Discv5.Imported.Secp256k1Verify.RISCV64.hash u).Contains p) :
      (scratchBuffer s size).Contains p := by
    rw [Discv5.Imported.Secp256k1Verify.RISCV64.hash, h.digest] at hit
    exact b.work_inside enough (slotIndex := 440) (n := 32) (by decide) p hit
  have sig (p : Addr) (hit : (signature u).Contains p) : (scratchBuffer s size).Contains p := by
    rw [signature, h.sig] at hit
    exact b.work_inside enough (slotIndex := 8) (n := 64) (by decide) p hit
  have lift := current.resident.lift
  have curve := current.resident.curve
  refine ⟨⟨⟨current.resident.code, current.grants, room, by rw [h.sp]; exact aligned,
    ⟨valid, even, fun p hit => reads p (b.stack.reads p (stackIn p hit))⟩,
    ⟨valid, even, fun p hit => write p (b.stack.writes p (stackIn p hit))⟩, ?_,
    fun p hit => reads p (b.output.reads p (srcIn p hit)),
    ?_, fun p hit => reads p (b.scratch.reads p (digest p hit)),
    ?_, fun p hit => reads p (b.scratch.reads p (sig p hit)),
    ⟨current.read.valid, ?_, current.read.reads⟩,
    fun p hit => mapped.fixed _ (by rw [← h.pc]; exact hit.2) (b.stack.writes _ (stackIn p hit.1)),
    fun p hit => mapped.fixed _ (by rw [← h.pc]; exact hit.2) (b.scratch.writes _ (destIn p hit.1)),
    ?_, ?_, ⟨?_, ?_, fun p hit => write p (b.scratch.writes p (destIn p hit))⟩,
    fun p hit => b.outputStack _ ⟨srcIn p hit.2, stackIn p hit.1⟩,
    fun p hit => b.scratchStack _ ⟨digest p hit.2, stackIn p hit.1⟩,
    fun p hit => b.scratchStack _ ⟨sig p hit.2, stackIn p hit.1⟩,
    fun p hit => b.scratchStack _ ⟨destIn p hit.2, stackIn p hit.1⟩,
    fun p hit => b.scratchOutput _ ⟨destIn p hit.1, srcIn p hit.2⟩, ?_, ?_⟩,
    current.fetch, ⟨lift.modulus, lift.inverse, lift.r2, lift.seven, lift.one, lift.exponent⟩⟩,
    ⟨curve.orderValue, curve.orderInverse, curve.orderOne, curve.orderR2, curve.orderExponent,
     curve.halfOrderValue, curve.gx, curve.gy, curve.fieldOne, curve.b3, curve.affineExponent,
     curve.fieldModulus, curve.fieldInverse, curve.fieldRadixSquare⟩⟩
  · rw [source, h.key]
    exact regionSlice_valid _ 32 33 b.output.valid (by change 32 + 33 ≤ 3208; decide)
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.hash, h.digest]
    exact regionSlice_valid _ 440 32 b.scratch.valid (by change 440 + 32 ≤ size; omega)
  · rw [signature, h.sig]
    exact regionSlice_valid _ 8 64 b.scratch.valid (by change 8 + 64 ≤ size; omega)
  · change u.pc.toNat % 8 = 0
    rw [h.pc]; cases image <;> decide
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.linked, h.pc, h.link]
    unfold Region.Contains
    cases image <;> decide +kernel
  · rw [h.link]; cases image <;> decide
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.destination, h.result]
    exact regionSlice_valid _ 472 8 b.scratch.valid (by change 472 + 8 ≤ size; omega)
  · change (u.reg 13).toNat % 8 = 0
    have align := b.arguments 11 (by decide)
    rw [h.result, scratchPtr, BitVec.toNat_add]
    change ((s.reg 11).toNat + 472) % 2^64 % 8 = 0
    omega
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.destination, h.result,
      Discv5.Imported.Secp256k1Verify.RISCV64.hash, h.digest]
    exact fun p hit => Crypto.HMACSHA256.regionSlices_disjoint _ 440 32 472 8 b.scratch.valid
      (by decide) (by change 472 + 8 ≤ size; omega) p ⟨hit.2, hit.1⟩
  · rw [Discv5.Imported.Secp256k1Verify.RISCV64.destination, h.result, signature, h.sig]
    exact fun p hit => Crypto.HMACSHA256.regionSlices_disjoint _ 8 64 472 8 b.scratch.valid
      (by decide) (by change 472 + 8 ≤ size; omega) p ⟨hit.2, hit.1⟩

end Verifier

end Discv5.ENRDecode.RISCV64
