import ImportedProofs.Discv5ENRDecode.RISCV64.Root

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

variable {s u v : CPU} {linked : LinkedImage} {rows : Array Record} {size : Nat} {input : ByteList}

theorem Table.total_fits (h : Table s u rows) : rows.size < 2^64 := by have := h.count; omega

theorem Table.row_tag (h : Table s u rows) {i : Nat} (inside : i < rows.size) :
    (Access.read (rowBase s i) .double).permitted u.mem = true := by
  have ok := h.field inside 0 (by decide) (by decide)
  rwa [BitVec.add_zero] at ok

theorem row_address (s : CPU) (i : Nat) :
    rowBase s 0 + BitVec.ofNat 64 (32 * i) = rowBase s i := by
  simp only [rowBase, Rlp.Layout.slotOffset, Nat.mul_zero, Nat.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add]

theorem Table.bound_branch (h : Table s u rows) (c : Cursor s u input rows) (limit : Nat)
    (small : limit < 2^64) :
    Branch.taken .geu (BitVec.ofNat 64 limit) (u.reg 22#5) = true ↔ rows.size ≤ limit := by
  simp only [Branch.taken, BitVec.ult_eq_decide, c.total, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.total_fits, Nat.mod_eq_of_lt small]
  simp

theorem Table.length_fits (h : Table s u rows) {i : Nat} (inside : i < rows.size) :
    (recordAt rows i).length < 2^64 := (h.row inside).2.2.1.1

theorem Table.offset_fits (h : Table s u rows) {i : Nat} (inside : i < rows.size) :
    (recordAt rows i).offset < 2^64 := (h.row inside).2.1.1

theorem Cursor.at132 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at132.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept132 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at138 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at138.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept138 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at152 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at152.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept152 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at164 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at164.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept164 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at172 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at172.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept172 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at186 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at186.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept186 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at202 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at202.out linked u) input rows := by
  apply c.keep
  intro r hr
  exact kept202 linked u r

theorem Cursor.at206 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at206.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept206 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at214 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at214.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept214 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Discv5.ENRDecode.RISCV64
