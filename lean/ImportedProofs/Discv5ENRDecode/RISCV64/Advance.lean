import ImportedProofs.Discv5ENRDecode.RISCV64.AdvanceBlock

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

theorem Cursor.at814 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at814.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept814 linked u r ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at836 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at836.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept836 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan814 (linked : LinkedImage) (s : CPU) (i : Nat) : Plan :=
  ⟨7, fetchGranules (linkedAddress linked + 814#64) 2 ++
    fetchGranules (linkedAddress linked + 816#64) 4 ++
    fetchGranules (linkedAddress linked + 820#64) 4 ++
    fetchGranules (linkedAddress linked + 824#64) 2 ++
    (fetchGranules (linkedAddress linked + 826#64) 4 ++ [.read (rowBase s (i + 1) + 24#64) .double]) ++
    fetchGranules (linkedAddress linked + 830#64) 4 ++
    fetchGranules (linkedAddress linked + 834#64) 2⟩

def plan836 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 836#64) 2 ++
    fetchGranules (linkedAddress linked + 838#64) 4⟩

def nextIndex (rows : Array Record) (i : Nat) := i + 1 + (recordAt rows (i + 1)).items

theorem Reading.advance (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 814#64) (later : i + 1 < rows.size)
    (idx : u.reg 23#5 = BitVec.ofNat 64 i) (count : u.reg 25#5 = BitVec.ofNat 64 n) :
    let v := Block.at814.out linked u
    Follows linked u (plan814 linked s i) v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.pc = linkedAddress linked + 234#64 ∧ v.reg 23#5 = BitVec.ofNat 64 (nextIndex rows i) ∧
    v.reg 25#5 = BitVec.ofNat 64 (n + 1) ∧ v.reg 24#5 = u.reg 24#5 ∧ v.reg 26#5 = u.reg 26#5 := by
  have addr : ((u.reg 23#5 + 1#64) <<< 5) + u.reg 21#5 = rowBase s (i + 1) := by
    rw [idx, r.cursor.first, BitVec.add_comm, ← row_address s (i + 1),
      show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (later.trans r.data.total_fits),
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm (i + 1)]
  have run := ready814 r.image pc (by rw [addr]; exact r.data.field later 24 (by decide) (by decide))
  obtain ⟨next, mem, _, index, size, _, _⟩ := values814 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at814 linked) mem, mem, next.trans ?_,
    index.trans ?_, size.trans ?_, kept814 linked u _ (by decide) (by decide) (by decide) (by decide) (by decide),
    kept814 linked u _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · rw [trace814, pc, addr]; simp [plan814, BitVec.add_assoc]
  · rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · rw [addr, r.data.items later, idx, nextIndex, BitVec.ofNat_add, BitVec.ofNat_add]
  · rw [count, BitVec.ofNat_add]


theorem Reading.required (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 836#64) :
    let v := Block.at836.out linked u
    Follows linked u (plan836 linked) v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.pc = if u.reg 26#5 = 3#64 then linkedAddress linked + 842#64 else linkedAddress linked + 1004#64 := by
  have run := ready836 r.image pc
  obtain ⟨next, mem, _⟩ := values836 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at836 linked) mem, mem, next.trans ?_⟩
  · rw [trace836, pc]; simp [plan836, BitVec.add_assoc]
  · simp [Branch.taken, pc, BitVec.add_assoc]

end Discv5.ENRDecode.RISCV64
