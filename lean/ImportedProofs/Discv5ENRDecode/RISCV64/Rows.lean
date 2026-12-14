import ImportedProofs.Discv5ENRDecode.RISCV64.Parsed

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
open Rlp.Layout (ItemsAt RecordAt WordAt read_word_at slotOffset)
open Rlp.Reference (Record WellFormed recordAt)
open Crypto.ARM64.Imported (caller_region_read)

variable {s u : CPU} {rows : Array Record} {i : Nat}

def rowBase (s : CPU) (i : Nat) := (tableRegion s).base + BitVec.ofNat 64 (slotOffset i)
def rowTag (row : Record) : Addr := if row.kind = .bytes then 1 else 2

structure Table (s u : CPU) (rows : Array Record) : Prop where
  contents : ItemsAt u.mem.read8 (tableRegion s) 24 rows
  access : Readable u.mem (tableRegion s)

theorem Table.count (h : Table s u rows) : rows.size ≤ 300 := by
  have n : 24 + 32 * rows.size ≤ 9624 := h.contents.1.2.2.2.1
  omega

theorem Table.row (h : Table s u rows) (inside : i < rows.size) :
    RecordAt u.mem.read8 (tableRegion s).base (slotOffset i) (recordAt rows i) := by
  rw [recordAt, Array.getElem?_eq_getElem inside]
  exact h.contents.2 ⟨i, inside⟩

theorem Table.grant (h : Table s u rows) (off : Nat) (aligned : off % 8 = 0)
    (fits : off + 8 ≤ 9624) :
    (Access.read ((tableRegion s).base + BitVec.ofNat 64 off) .double).permitted u.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ h.access.valid h.access.reads off 8 fits⟩
  have align := h.contents.1.1.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Table.field (h : Table s u rows) (inside : i < rows.size)
    (d : Nat) (aligned : d % 8 = 0) (fits : d ≤ 24) :
    (Access.read (rowBase s i + BitVec.ofNat 64 d) .double).permitted u.mem = true := by
  rw [rowBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  have n := h.count
  apply h.grant <;> unfold slotOffset <;> omega

theorem Table.head (h : Table s u rows) :
    u.mem.read64 ((tableRegion s).base + 8#64) = 24#64 ∧
    u.mem.read64 ((tableRegion s).base + 16#64) = BitVec.ofNat 64 rows.size :=
  ⟨read_word_at h.contents.1.2.2.2.2.1, read_word_at h.contents.1.2.2.2.2.2⟩

theorem Table.tag (h : Table s u rows) (inside : i < rows.size) :
    u.mem.read64 (rowBase s i) = rowTag (recordAt rows i) := by
  rw [rowBase, read_word_at (h.row inside).1, rowTag]
  split <;> rfl

theorem Table.offset (h : Table s u rows) (inside : i < rows.size) :
    u.mem.read64 (rowBase s i + 8#64) = BitVec.ofNat 64 (recordAt rows i).offset := by
  have val := read_word_at (h.row inside).2.1
  rw [BitVec.ofNat_add] at val
  rw [rowBase, BitVec.add_assoc]
  exact val

theorem Table.length (h : Table s u rows) (inside : i < rows.size) :
    u.mem.read64 (rowBase s i + 16#64) = BitVec.ofNat 64 (recordAt rows i).length := by
  have val := read_word_at (h.row inside).2.2.1
  rw [BitVec.ofNat_add] at val
  rw [rowBase, BitVec.add_assoc]
  exact val

theorem Table.items (h : Table s u rows) (inside : i < rows.size) :
    u.mem.read64 (rowBase s i + 24#64) = BitVec.ofNat 64 (recordAt rows i).items := by
  have val := read_word_at (h.row inside).2.2.2
  rw [BitVec.ofNat_add] at val
  rw [rowBase, BitVec.add_assoc]
  exact val

end Discv5.ENRDecode.RISCV64
