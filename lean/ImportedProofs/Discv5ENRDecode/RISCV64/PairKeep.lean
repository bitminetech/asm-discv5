import ImportedProofs.Discv5ENRDecode.RISCV64.ListSize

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

def PairKept (u v : CPU) := ∀ r ∈ ([2,9,18,19,20,21,22,23,24,25,26,30,31] : List Reg),
  v.reg r = u.reg r

theorem PairKept.trans {t : CPU} (x : PairKept u v) (y : PairKept v t) : PairKept u t :=
  fun r h => (y r h).trans (x r h)

theorem PairKept.cursor (x : PairKept u v) (c : Cursor s u input rows) : Cursor s v input rows :=
  c.keep fun r h => x r ((by decide +kernel :
    ∀ k ∈ ([2,9,18,19,20,21,22] : List Reg), k ∈ ([2,9,18,19,20,21,22,23,24,25,26,30,31] : List Reg)) r h)

theorem PairKept.args (x : PairKept u v) (a : KeyArguments s u input key) : KeyArguments s v input key :=
  ⟨(x 30 (by decide)).trans a.ptr, (x 31 (by decide)).trans a.width⟩

theorem HeaderPath.pair_kept {p : Plan} (h : HeaderPath linked u p v) : PairKept u v := by
  intro x hx
  refine h.kept x ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pair_kept334 (linked : LinkedImage) (u : CPU) :
    PairKept u (Block.at334.out linked u) := by
  intro r h
  refine kept334 linked u r ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pair_kept404 (linked : LinkedImage) (u : CPU) :
    PairKept u (Block.at404.out linked u) := by
  intro r h
  refine kept404 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pair_kept420 (linked : LinkedImage) (u : CPU) :
    PairKept u (Block.at420.out linked u) := by
  intro r h
  refine kept420 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan404 (linked : LinkedImage) (s : CPU) (n : Nat) : Plan :=
  ⟨5, fetchGranules (linkedAddress linked + 404#64) 4 ++
    fetchGranules (linkedAddress linked + 408#64) 2 ++
    (fetchGranules (linkedAddress linked + 410#64) 4 ++ [.write (pairBase s n + 8#64) .word]) ++
    (fetchGranules (linkedAddress linked + 414#64) 4 ++ [.write (pairBase s n + 12#64) .word]) ++
    fetchGranules (linkedAddress linked + 418#64) 2⟩

def plan420 (linked : LinkedImage) (s : CPU) (n : Nat) : Plan :=
  ⟨7, (fetchGranules (linkedAddress linked + 420#64) 4 ++ [.write (pairBase s n + 8#64) .word]) ++
    (fetchGranules (linkedAddress linked + 424#64) 4 ++ [.write (pairBase s n + 12#64) .word]) ++
    fetchGranules (linkedAddress linked + 428#64) 2 ++
    fetchGranules (linkedAddress linked + 430#64) 4 ++
    fetchGranules (linkedAddress linked + 434#64) 4 ++
    fetchGranules (linkedAddress linked + 438#64) 2 ++
    fetchGranules (linkedAddress linked + 440#64) 4⟩

theorem HeaderPath.value_args {p : Plan} (path : HeaderPath linked u p v) (a : ValueArgs s u n value) :
    ValueArgs s v n value :=
  ⟨(path.kept 6 (by decide) (by decide) (by decide)).trans a.start,
    (path.kept 7 (by decide) (by decide) (by decide)).trans a.width,
    (path.kept 16 (by decide) (by decide) (by decide)).trans a.slot⟩

end Discv5.ENRDecode.RISCV64
