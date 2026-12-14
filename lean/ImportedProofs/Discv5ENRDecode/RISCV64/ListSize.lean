import ImportedProofs.Discv5ENRDecode.RISCV64.ListShift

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

open Discv5.RLPHeader (lengthBytes lengthBytes_bound lengthBytes_positive)

def listPlan (linked : LinkedImage) (x : Addr) : Plan :=
  let first := plan386 linked
  if x.toNat ≤ 55 then first else (first +++ plan396 linked) +++ shiftPlan linked (lengthBytes x)

theorem list_bound (linked : LinkedImage) (x : Addr) :
    (listPlan linked x).steps ≤ 28 := by
  unfold listPlan
  split
  · change 3 ≤ 28; decide
  · change 4 + (shiftPlan linked (lengthBytes x)).steps ≤ 28
    rw [shift_steps]
    have := lengthBytes_bound x
    omega

theorem list_header (image : Resident linked u) (pc : u.pc = linkedAddress linked + 386#64) :
    ∃ v, HeaderPath linked u (listPlan linked (u.reg 7#5)) v ∧ v.pc = linkedAddress linked + 404#64 ∧
      v.reg 5#5 = BitVec.ofNat 64 (listHeaderSize (u.reg 7#5)) := by
  have run := ready386 image pc
  obtain ⟨next, mem, one, _⟩ := values386 linked u
  have first : HeaderPath linked u (plan386 linked) (Block.at386.out linked u) := by
    refine ⟨run.follows rfl ?_, run.loaded, mem, fun x a _ c => kept386 linked u x a c⟩
    rw [trace386, pc]; simp [plan386, BitVec.add_assoc]
  have cond : Branch.taken .geu 55#64 (u.reg 7#5) = true ↔ (u.reg 7#5).toNat ≤ 55 := by
    simp [Branch.taken, BitVec.ult_eq_decide]
  simp only [pc, cond, BitVec.add_assoc, BitVec.reduceAdd] at next
  by_cases small : (u.reg 7#5).toNat ≤ 55
  · simp only [listPlan, listHeaderSize, if_pos small]
    exact ⟨_, first, next.trans (if_pos small), one⟩
  rw [if_neg small] at next
  have start := ready396 first.image next
  obtain ⟨here, same, temp⟩ := values396 linked (Block.at386.out linked u)
  have setup : HeaderPath linked (Block.at386.out linked u) (plan396 linked)
      (Block.at396.out linked (Block.at386.out linked u)) := by
    refine ⟨start.follows rfl ?_, start.loaded, same, fun x _ b _ => kept396 linked _ x b⟩
    rw [trace396, next]; rfl
  have positive := lengthBytes_positive (u.reg 7#5) (Nat.lt_of_not_ge small)
  obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [first.kept 7#5 (by decide) (by decide) (by decide)] at temp
  rw [next, BitVec.add_assoc] at here
  obtain ⟨v, path, endPC, result⟩ := shift_loop linked k _ start.loaded here (by rw [temp, eq])
  simp only [listPlan, listHeaderSize, if_neg small, eq]
  refine ⟨_, (first.join setup).join path, endPC, result.trans ?_⟩
  change _ = BitVec.ofNat 64 (1 + lengthBytes (u.reg 7#5))
  rw [kept396 linked _ 5#5 (by decide), one, eq, BitVec.ofNat_add 1 k.succ]

end Discv5.ENRDecode.RISCV64
