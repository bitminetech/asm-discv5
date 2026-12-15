import ImportedProofs.Discv5ENRDecode.RISCV64.PointImage
import ImportedProofs.Discv5ENRDecode.RISCV64.PointEntry

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace Point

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
open Discv5.Imported.Secp256k1Decompress.RISCV64
  (Entry CallableEntry images scope stack fetchRegion LiftTable image_fits image_address)
variable {s u v : CPU} {base : Addr} {image : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}

open Discv5.Imported.Secp256k1Decompress.RISCV64 (source)
open Crypto.HMACSHA256 (stackRegion)

structure Arguments (image : LinkedImage) (s u : CPU) : Prop where
  pc : u.pc = decompressAddress image
  link : u.reg 1 = resumePC image 854
  sp : u.reg 2 = frameBase s
  key : u.reg 10 = fieldPtr s 32
  result : u.reg 11 = s.reg 11 + 376#64

theorem Arguments.stack_eq (h : Arguments image s u) :
    stack u = regionSlice (stackBuffer s) 1152 784 := by
  rw [stack, h.sp]
  simp [stackBuffer, stackRegion, regionSlice, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Arguments.stack_in (h : Arguments image s u) (b : Buffers s input size) :
    ∀ a, (stack u).Contains a → (stackBuffer s).Contains a := by
  rw [h.stack_eq]
  exact regionSlice_inside _ _ _ b.stack.valid (by change 1152 + 784 ≤ 2064; decide)

theorem Arguments.key_in (h : Arguments image s u) (b : Buffers s input size) :
    ∀ a, (source u).Contains a → (outputBuffer s).Contains a := by
  rw [source, h.key]
  exact b.field_inside (by decide)

theorem Arguments.dest_in (h : Arguments image s u) (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∀ a, (Discv5.Imported.Secp256k1Decompress.RISCV64.destination u).Contains a →
      (scratchBuffer s size).Contains a := by
  rw [Discv5.Imported.Secp256k1Decompress.RISCV64.destination, h.result]
  exact regionSlice_inside _ 376 64 b.scratch.valid (by change 376 + 64 ≤ size; omega)

theorem Arguments.admit (h : Arguments image s u) (b : Buffers s input size) (enough : 10240 ≤ size)
    (mapped : Mapped (decompressAddress image) s) (f : Frozen s u)
    (perm : SamePermission s u) (reads : KeepsReads s u) : CallableEntry u := by
  have current : Mapped u.pc u := h.pc.symm ▸ mapped.after f perm
  have stackIn := h.stack_in b
  have srcIn := h.key_in b
  have destIn := h.dest_in b enough
  have room : 784 ≤ (u.reg 2).toNat := by
    have fit := b.available
    rw [h.sp, frameBase, BitVec.toNat_sub_of_le (show (128#64).toNat ≤ (s.reg 2).toNat from Nat.le_trans (by decide) fit)]
    change 784 ≤ (s.reg 2).toNat - 128
    omega
  have aligned := b.frame_aligned
  have valid : (stack u).Valid := by rw [h.stack_eq]; exact regionSlice_valid _ _ _ b.stack.valid (by change 1152 + 784 ≤ 2064; decide)
  have even : (stack u).base.toNat % 8 = 0 := by
    change (u.reg 2 - 784#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le room, h.sp]
    change ((frameBase s).toNat - 784) % 8 = 0
    omega
  have write (p) (prior : s.mem.canWrite p 1 = true) : u.mem.canWrite p 1 = true := by
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm] at prior ⊢
    rw [← perm]
    exact prior
  refine ⟨⟨current.loaded, current.grants, room, by rw [h.sp]; exact aligned,
    ⟨valid, even, fun p hit => reads p (b.stack.reads p (stackIn p hit))⟩,
    ⟨valid, even, fun p hit => write p (b.stack.writes p (stackIn p hit))⟩, ?_,
    fun p hit => reads p (b.output.reads p (srcIn p hit)),
    ⟨current.read.valid, ?_, current.read.reads⟩,
    fun p hit => mapped.fixed _ (by rw [← h.pc]; exact hit.2) (b.stack.writes _ (stackIn p hit.1)),
    fun p hit => mapped.fixed _ (by rw [← h.pc]; exact hit.2) (b.scratch.writes _ (destIn p hit.1)),
    ?_, ?_, ⟨?_, ?_, fun p hit => write p (b.scratch.writes p (destIn p hit))⟩,
    fun p hit => b.outputStack _ ⟨srcIn p hit.2, stackIn p hit.1⟩,
    fun p hit => b.scratchStack _ ⟨destIn p hit.2, stackIn p hit.1⟩,
    fun p hit => b.scratchOutput _ ⟨destIn p hit.1, srcIn p hit.2⟩⟩,
    current.fetch, current.table, current.inverse⟩
  · rw [source, h.key]
    exact regionSlice_valid _ 32 33 b.output.valid (by change 32 + 33 ≤ 3208; decide)
  · change u.pc.toNat % 8 = 0
    rw [h.pc]; cases image <;> decide
  · rw [Discv5.Imported.Secp256k1Decompress.RISCV64.linked, h.pc, h.link]
    unfold Region.Contains
    cases image <;> decide +kernel
  · rw [h.link]; cases image <;> decide
  · rw [Discv5.Imported.Secp256k1Decompress.RISCV64.destination, h.result]
    exact regionSlice_valid _ 376 64 b.scratch.valid (by change 376 + 64 ≤ size; omega)
  · change (u.reg 11).toNat % 8 = 0
    have align := b.arguments 11 (by decide)
    rw [h.result, BitVec.toNat_add]
    change ((s.reg 11).toNat + 376) % 2^64 % 8 = 0
    omega

end Point

end Discv5.ENRDecode.RISCV64
