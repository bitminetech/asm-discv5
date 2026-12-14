import ImportedProofs.Discv5ENRDecode.RISCV64.ValueWrites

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

def pairPlan (linked : LinkedImage) (s : CPU) (n i : Nat) (value : Record) : Plan :=
  plan334 linked s n i +++
    (if value.kind = .bytes then plan420 linked s n else listStores linked s n value)

def valueExit (linked : LinkedImage) (s u : CPU) (input : ByteList) (key value : Record) : Prop :=
  if value.kind = .bytes then DispatchArgs linked s u input key value
  else u.pc = linkedAddress linked + 814#64

theorem pair_cost (linked : LinkedImage) (s : CPU) (n i : Nat) (value : Record) :
    (pairPlan linked s n i value).steps ≤ 48 := by
  unfold pairPlan
  split
  · change 22 ≤ 48; decide
  · change 15 + ((listPlan linked (BitVec.ofNat 64 value.length)).steps + 5) ≤ 48
    have := list_bound linked (BitVec.ofNat 64 value.length)
    omega

theorem Reading.write_pair (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 334#64) (b : Buffers s input size) (enough : 10240 ≤ size)
    (perm : SamePermission s u) (args : PairArgs s u input key n i) (small : n < 128) (hi : i < rows.size)
    (fit : key.length < 2^64) :
    let val := recordAt rows i
    ∃ v, Follows linked u (pairPlan linked s n i val) v ∧ Reading linked s input rows v ∧ PairKept u v ∧
      v.mem = putPair u.mem (pairBase s n) key val ∧ valueExit linked s v input key val := by
  obtain ⟨first, here, mem, data, next⟩ := r.write_head pc b enough perm args small hi
  have keep := pair_kept334 linked u
  have access : SamePermission s (Block.at334.out linked u) := fun p => (perm p).trans (first.permissions p)
  have table := (b.pair_frame small u.mem key (recordAt rows i)).table b enough small r.data
  by_cases kind : (recordAt rows i).kind = .bytes
  · rw [if_pos kind] at next
    obtain ⟨last, image, kept, state, written⟩ := bytes_store b here access next small data
      (keep.args args.args) fit
    rw [mem] at written
    simp only [pairPlan, valueExit, if_pos kind]
    have eq : (Block.at420.out linked (Block.at334.out linked u)).mem =
        putPair u.mem (pairBase s n) key (recordAt rows i) := by
      simp only [putPair, rowValueFields, if_pos kind]
      exact written
    exact ⟨_, first.thenPath last, ⟨image, kept.cursor here.cursor, table.keep eq⟩, keep.trans kept, eq, state⟩
  · rw [if_neg kind] at next
    obtain ⟨v, last, image, kept, endPC, written⟩ := list_store b here.image access next small data
    rw [mem] at written
    simp only [pairPlan, valueExit, if_neg kind]
    have eq : v.mem = putPair u.mem (pairBase s n) key (recordAt rows i) := by
      simp only [putPair, rowValueFields, if_neg kind]
      exact written
    exact ⟨_, first.thenPath last, ⟨image, kept.cursor here.cursor, table.keep eq⟩, keep.trans kept, eq, endPC⟩

end Discv5.ENRDecode.RISCV64
