import ImportedProofs.Discv5ENRDecode.RISCV64.RootBlocks

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 250000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Rlp.Layout (ItemsAt)

variable {s u v : CPU} {linked : LinkedImage} {rows : Array Record} {size : Nat} {input : ByteList}

structure Fixed (s u : CPU) (input : ByteList) : Prop where
  stack : u.reg 2#5 = frameBase s
  record : u.reg 9#5 = s.reg 10
  scratch : u.reg 18#5 = s.reg 11
  output : u.reg 19#5 = s.reg 12
  payload : u.reg 20#5 = s.reg 10 + BitVec.ofNat 64 input.offset

structure Cursor (s u : CPU) (input : ByteList) (rows : Array Record) : Prop extends Fixed s u input where
  first : u.reg 21#5 = rowBase s 0
  total : u.reg 22#5 = BitVec.ofNat 64 rows.size

theorem Table.keep (table : Table s u rows) (same : v.mem = u.mem) : Table s v rows :=
  ⟨by rw [same]; exact table.contents, by rw [same]; exact table.access⟩

theorem Fixed.keep (f : Fixed s u input)
    (kept : ∀ r ∈ ([2, 9, 18, 19, 20] : List Reg), v.reg r = u.reg r) :
    Fixed s v input :=
  ⟨(kept 2 (by decide)).trans f.stack, (kept 9 (by decide)).trans f.record,
   (kept 18 (by decide)).trans f.scratch, (kept 19 (by decide)).trans f.output,
   (kept 20 (by decide)).trans f.payload⟩

theorem Cursor.keep (f : Cursor s u input rows)
    (kept : ∀ r ∈ ([2, 9, 18, 19, 20, 21, 22] : List Reg), v.reg r = u.reg r) :
    Cursor s v input rows := by
  refine ⟨f.toFixed.keep ?_, (kept 21 (by decide)).trans f.first, (kept 22 (by decide)).trans f.total⟩
  exact fun r h => kept r ((by decide +kernel :
    ∀ x ∈ ([2,9,18,19,20] : List Reg), x ∈ ([2,9,18,19,20,21,22] : List Reg)) r h)

theorem tag_list (row : Record) : Branch.taken .ne (rowTag row) 2#64 = true ↔ row.kind ≠ .list := by
  cases h : row.kind <;> simp [rowTag, h, Branch.taken]

theorem tag_bytes (row : Record) : Branch.taken .ne (rowTag row) 1#64 = true ↔ row.kind ≠ .bytes := by
  cases h : row.kind <;> simp [rowTag, h, Branch.taken]

theorem Table.root_grants (h : Table s u rows) (f : Fixed s u input)
    (image : Resident linked u) (pc : u.pc = linkedAddress linked + 106#64) :
    Executed linked u .at106 (Block.at106.out linked u) := by
  have eq : u.reg 18#5 + 480#64 = (tableRegion s).base := by rw [f.scratch]; rfl
  apply ready106 image pc
  · rw [eq]; exact h.grant 8 (by decide) (by decide)
  · rw [eq]; exact h.grant 16 (by decide) (by decide)
  · rw [eq, h.head.1]
    exact h.grant 24 (by decide) (by decide)

theorem Table.root_shape (h : Table s u rows) (nonempty : 0 < rows.size) (f : Fixed s u input)
    (pc : u.pc = linkedAddress linked + 106#64) :
    let v := Block.at106.out linked u
    v.pc = (if (recordAt rows 0).kind = .list then linkedAddress linked + 132#64
      else linkedAddress linked + 1004#64) ∧ Cursor s v input rows ∧ v.mem = u.mem := by
  have outputs := values106 linked u
  have keeps := kept106 linked u
  generalize Block.at106.out linked u = v at outputs keeps ⊢
  dsimp only at outputs ⊢
  obtain ⟨next, mem, _, _, _, _, first, total⟩ := outputs
  have eq : u.reg 18#5 + 480#64 = (tableRegion s).base := by rw [f.scratch]; rfl
  rw [eq, h.head.1] at first next
  rw [eq, h.head.2] at total
  have root : u.mem.read64 ((tableRegion s).base + 24#64) = rowTag (recordAt rows 0) := by
    have tag := h.tag (i := 0) nonempty
    rw [rowBase, show Rlp.Layout.slotOffset 0 = 24 from rfl] at tag
    exact tag
  simp only [root, pc] at next
  have pos : rowBase s 0 = (tableRegion s).base + 24#64 := rfl
  rw [← pos] at first
  refine ⟨next.trans ?_, ⟨f.keep (v := v) ?_, first, total⟩, mem⟩
  · simp [tag_list, BitVec.add_assoc]
  · intro x member
    refine keeps x ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> decide

end Discv5.ENRDecode.RISCV64
