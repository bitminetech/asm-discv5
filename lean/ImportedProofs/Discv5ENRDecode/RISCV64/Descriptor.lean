import ImportedProofs.Discv5ENRDecode.RISCV64.Length

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (entry_read64_cells caller_region_read caller_region_contains_offset)

variable {linked : LinkedImage} {s u : CPU} {input : ByteList} {size : Nat}

theorem Buffers.header_fits (b : Buffers s input size) : 24 ≤ input.size := by
  obtain ⟨header, _, _, payload⟩ := b.inputLayout
  omega

theorem Buffers.data_fits (b : Buffers s input size) : input.bytes.size < 2^64 := by
  have size : (s.reg 10).toNat + input.size ≤ 2^64 := b.record.valid
  obtain ⟨header, _, _, payload⟩ := b.inputLayout
  omega

theorem descriptor_byte (b : Buffers s input size) (call : AtZero linked s u)
    (off : Nat) (fits : off + 8 ≤ 24) (i : Nat) (hi : i < 8) :
    (cleared u).mem.cells (s.reg 10 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
    s.mem.cells (s.reg 10 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply zero_input call b
  exact caller_region_contains_offset _ b.record.valid _ (Nat.lt_of_lt_of_le (by omega) b.header_fits)

theorem descriptor_grant (b : Buffers s input size) (call : AtZero linked s u)
    (off : Nat) (fits : off + 8 ≤ 24) (aligned : off % 8 = 0) :
    (Access.read ((cleared u).reg 9 + BitVec.ofNat 64 off) .double).permitted (cleared u).mem = true := by
  rw [cleared_reg u 9 (by decide) (by decide), call.record]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  rw [canRead_same_cells _ _ _ _ (descriptor_byte b call off fits)]
  refine ⟨?_, caller_region_read _ _ b.record.valid b.record.reads off 8 (fits.trans b.header_fits)⟩
  have a := b.arguments 10 (by simp)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem length_value (b : Buffers s input size) (call : AtZero linked s u) :
    (lengthWord (cleared u)).toNat = input.bytes.size := by
  rw [lengthWord, cleared_reg u 9 (by decide) (by decide), call.record,
    entry_read64_cells _ _ _ (descriptor_byte b call 16 (by decide)), b.bytes.count,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.data_fits]

theorem offset_value (b : Buffers s input size) (call : AtZero linked s u) :
    (cleared u).mem.read64 ((cleared u).reg 9 + 8#64) = BitVec.ofNat 64 input.offset := by
  rw [cleared_reg u 9 (by decide) (by decide), call.record,
    entry_read64_cells _ _ _ (descriptor_byte b call 8 (by decide)), b.bytes.offset]

end Discv5.ENRDecode.RISCV64
