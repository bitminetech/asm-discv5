import ImportedProofs.Discv5ENRDecode.RISCV64.SlotFrame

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

theorem SlotFrame.table (f : SlotFrame s n u.mem m) (b : Buffers s input size)
    (enough : 10240 ≤ size) (small : n < 128) (h : Table s u rows) :
    Table s {u with mem := m} rows :=
  WritesOutput.table (v := {u with mem := m}) (f.output b small) b enough h

theorem word_preserves_write (m : Memory) (a p : Addr) (v : BitVec 32) :
    (Access.write a .word).permitted (m.write32 p v) = (Access.write a .word).permitted m := by
  simp [Access.permitted, Arm64.Memory.canWrite, Arm64.Memory.write32]

theorem word_preserves_read (m : Memory) (a p : Addr) (v : BitVec 32)
    (read : (Access.read a .double).permitted m = true) :
    (Access.read a .double).permitted (m.write32 p v) = true := by
  simp only [Access.permitted, Bool.and_eq_true] at read ⊢
  exact ⟨read.1, Crypto.ARM64.Imported.canRead_write32 _ _ _ _ _ read.2⟩

structure PairArgs (s u : CPU) (input : ByteList) (key : Record) (n i : Nat) : Prop where
  count : u.reg 25#5 = BitVec.ofNat 64 n
  value : u.reg 29#5 = BitVec.ofNat 64 i
  args : KeyArguments s u input key

theorem PairArgs.target (a : PairArgs s u input key n i) (cur : Cursor s u input rows) :
    (u.reg 19#5 + 136#64) + u.reg 25#5 * 24#64 = pairBase s n := by
  rw [a.count, cur.output, pairBase, BitVec.add_assoc, BitVec.ofNat_add,
    Nat.mul_comm 24, BitVec.ofNat_mul]

theorem PairArgs.row (a : PairArgs s u input key n i) (cur : Cursor s u input rows)
    (fit : i < 2^64) :
    (u.reg 29#5 <<< 5) + u.reg 21#5 = rowBase s i := by
  rw [a.value, cur.first, BitVec.add_comm, ← row_address s i]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm i]

theorem PairArgs.offset (a : PairArgs s u input key n i) (cur : Cursor s u input rows) :
    (u.reg 30#5 - u.reg 20#5).setWidth 32 = BitVec.ofNat 32 key.offset := by
  rw [a.args.ptr, cur.payload, payloadStart, wireAddr, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_comm _ (BitVec.ofNat 64 key.offset), BitVec.add_sub_cancel]
  exact truncateWord _

theorem PairArgs.width (a : PairArgs s u input key n i) :
    (u.reg 31#5).setWidth 32 = BitVec.ofNat 32 key.length := by
  rw [a.args.width]
  exact truncateWord _

theorem Cursor.at334 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at334.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept334 linked u r ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Reading.write_ready (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 334#64) (b : Buffers s input size)
    (perm : SamePermission s u) (args : PairArgs s u input key n i) (small : n < 128) (hi : i < rows.size) :
    Executed linked u .at334 (Block.at334.out linked u) := by
  apply ready334 r.image pc
  all_goals simp only [args.target r.cursor, args.row r.cursor (hi.trans r.data.total_fits), word_preserves_write]
  · have g := b.write_field small 0 (by decide) (by decide) perm
    rw [BitVec.add_zero] at g
    exact g
  · exact b.write_field small 4 (by decide) (by decide) perm
  · apply word_preserves_read; apply word_preserves_read; exact r.data.row_tag hi
  · exact b.write_field small 16 (by decide) (by decide) perm
  · apply word_preserves_read; apply word_preserves_read; apply word_preserves_read
    exact r.data.field hi 8 (by decide) (by decide)
  · apply word_preserves_read; apply word_preserves_read; apply word_preserves_read
    exact r.data.field hi 16 (by decide) (by decide)

end Discv5.ENRDecode.RISCV64
