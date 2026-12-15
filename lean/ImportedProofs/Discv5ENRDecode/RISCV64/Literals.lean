import ImportedProofs.Discv5ENRDecode.RISCV64.Advance
import ImportedProofs.Discv5ENRDecode.RISCV64.TwoBlocks
import ImportedProofs.Discv5ENRDecode.RISCV64.ThreeBlocks
import ImportedProofs.Discv5ENRDecode.RISCV64.FourBlocks
import ImportedProofs.Discv5ENRDecode.RISCV64.NineBlocks
import ImportedProofs.Discv5ENRDecode.RISCV64.PortBlocks
import ImportedProofs.Discv5ENRDecode.RISCV64.UpdateBlocks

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
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open Portable (SlotView pairRowWords rowValueFields listHeaderSize truncateWord)
open Crypto.ARM64.Imported (read32_write32 read32_write32_disjoint write32_cells_outside
  caller_outside_delta caller_region_write entry_read64_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

variable {n i : Nat} {value : Record} {m m' : Memory}

def keyRegion (linked : LinkedImage) : Crypto.Baseline.Region := ⟨keysBase linked, 33⟩

structure Literals (linked : LinkedImage) (u : CPU) : Prop where
  area : Readable u.mem (keyRegion linked)
  bytes : ∀ i : Nat, i < 33 → u.mem.read8 (keysBase linked + BitVec.ofNat 64 i) = keyTable[i]!

theorem Literals.keep (k : Literals linked u) (mem : v.mem = u.mem) : Literals linked v :=
  ⟨by rw [mem]; exact k.area, by rw [mem]; exact k.bytes⟩

theorem keys_alignment (linked : LinkedImage) : (keysBase linked).toNat % 4 = 0 := by
  cases linked <;> decide

theorem Literals.byte (k : Literals linked u) (i : Nat) (fit : i < 33) :
    (Access.read (keysBase linked + BitVec.ofNat 64 i) .byte).permitted u.mem = true := by
  have rd := k.area.reads _ (Crypto.ARM64.Imported.caller_region_contains_offset _ k.area.valid i fit)
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨Nat.mod_one _, rd⟩

theorem Literals.half (k : Literals linked u) (i : Nat) (fit : i + 2 ≤ 33) (align : i % 2 = 0) :
    let p := keysBase linked + BitVec.ofNat 64 i
    (p.toNat % 2 = 0 ∧ u.mem.canRead p 2 = true) ∧
      (Access.read p .byte).permitted u.mem = true ∧
      (Access.read (p + 1#64) .byte).permitted u.mem = true := by
  refine ⟨⟨?_, Crypto.ARM64.Imported.caller_region_read _ _ k.area.valid k.area.reads i 2 fit⟩,
      k.byte i (by omega), ?_⟩
  · have := keys_alignment linked
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have next := k.byte (i + 1) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at next
    exact next

theorem Literals.word (k : Literals linked u) (i : Nat) (fit : i + 4 ≤ 33) (align : i % 4 = 0) :
    (Access.read (keysBase linked + BitVec.ofNat 64 i) .word).permitted u.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, Crypto.ARM64.Imported.caller_region_read _ _ k.area.valid k.area.reads i 4 fit⟩
  have := keys_alignment linked
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem Literals.at_delta (k : Literals linked u) (i j : Nat) (fit : i + j < 33) :
    u.mem.read8 (keysBase linked + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = keyTable[i + j]! := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact k.bytes _ fit

theorem Literals.read_half (k : Literals linked u) (i : Nat) (fit : i + 2 ≤ 33) :
    readValue u.mem (keysBase linked + BitVec.ofNat 64 i) 2 =
      keyTable[i + 1]! ++ keyTable[i]! := by
  rw [readValue, readValue, k.bytes i (by omega), k.at_delta i 1 (by omega)]
  rfl

theorem Literals.read_word (k : Literals linked u) (i : Nat) (fit : i + 4 ≤ 33) :
    u.mem.read32 (keysBase linked + BitVec.ofNat 64 i) =
      keyTable[i + 3]! ++ keyTable[i + 2]! ++ keyTable[i + 1]! ++ keyTable[i]! := by
  rw [Arm64.Memory.read32, BitVec.add_zero, k.bytes i (by omega), k.at_delta i 1 (by omega), k.at_delta i 2 (by omega),
    k.at_delta i 3 (by omega)]

end Discv5.ENRDecode.RISCV64
