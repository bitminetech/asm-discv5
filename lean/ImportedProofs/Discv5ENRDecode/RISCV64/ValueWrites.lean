import ImportedProofs.Discv5ENRDecode.RISCV64.PairKeep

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

def listStores (linked : LinkedImage) (s : CPU) (n : Nat) (value : Record) :=
  listPlan linked (BitVec.ofNat 64 value.length) +++ plan404 linked s n

theorem list_store (b : Buffers s input size) (image : Resident linked u) (perm : SamePermission s u)
    (pc : u.pc = linkedAddress linked + 386#64) (small : n < 128) (a : ValueArgs s u n value) :
    let k := BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 value.length))
    ∃ v, Follows linked u (listStores linked s n value) v ∧ Resident linked v ∧
      PairKept u v ∧ v.pc = linkedAddress linked + 814#64 ∧
      v.mem = putValue u.mem (pairBase s n) (BitVec.ofNat 64 value.offset - k)
        (BitVec.ofNat 64 value.length + k) := by
  obtain ⟨t, path, here, bytes⟩ := list_header image pc
  rw [a.width] at path bytes
  have args := path.value_args a
  have access : SamePermission s t := fun p => (perm p).trans (path.path.permissions p)
  have run := ready404 path.image here (by rw [args.slot]; exact b.write_field small 8 (by decide) (by decide) access)
    (by rw [word_preserves_write, args.slot]; exact b.write_field small 12 (by decide) (by decide) access)
  have events : Follows linked t (plan404 linked s n) (Block.at404.out linked t) := by
    apply run.follows rfl
    rw [trace404, here, args.slot]; simp [plan404, BitVec.add_assoc]
  obtain ⟨next, mem, _, _⟩ := values404 linked t
  refine ⟨_, path.path.thenPath events, run.loaded, path.pair_kept.trans (pair_kept404 _ _),
    next.trans ?_, mem.trans ?_⟩
  · rw [here, BitVec.add_assoc]; rfl
  · rw [args.slot, args.start, args.width, path.mem, bytes]; rfl

def dispatchPC (linked : LinkedImage) (key : Record) :=
  if key.length = 2 then linkedAddress linked + 444#64 else linkedAddress linked + 538#64

def keysBase (linked : LinkedImage) := linkedAddress linked + 1040#64

structure DispatchArgs (linked : LinkedImage) (s u : CPU) (input : ByteList) (key value : Record) : Prop where
  pc : u.pc = dispatchPC linked key
  keyArgs : KeyArguments s u input key
  ptr : u.reg 6#5 = payloadStart s input value
  len : u.reg 7#5 = BitVec.ofNat 64 value.length
  keys : u.reg 15#5 = keysBase linked

theorem bytes_store (b : Buffers s input size) (r : Reading linked s input rows u)
    (perm : SamePermission s u) (pc : u.pc = linkedAddress linked + 420#64)
    (small : n < 128) (a : ValueArgs s u n value) (k : KeyArguments s u input key)
    (fit : key.length < 2^64) :
    let v := Block.at420.out linked u
    Follows linked u (plan420 linked s n) v ∧ Resident linked v ∧ PairKept u v ∧
    DispatchArgs linked s v input key value ∧
    v.mem = putValue u.mem (pairBase s n) (BitVec.ofNat 64 value.offset) (BitVec.ofNat 64 value.length) := by
  have run := ready420 r.image pc (by rw [a.slot]; exact b.write_field small 8 (by decide) (by decide) perm)
    (by rw [word_preserves_write, a.slot]; exact b.write_field small 12 (by decide) (by decide) perm)
  obtain ⟨next, mem, ptr, keys, _⟩ := values420 linked u
  have keep := pair_kept420 linked u
  refine ⟨run.follows rfl ?_, run.loaded, keep, ⟨next.trans ?_, keep.args k, ptr.trans ?_,
    (kept420 linked u 7 (by decide) (by decide) (by decide)).trans a.width, keys.trans ?_⟩, mem.trans ?_⟩
  · rw [trace420, pc, a.slot]; simp [plan420, BitVec.add_assoc]
  · have test : u.reg 31#5 = 2#64 ↔ key.length = 2 := by
      rw [k.width]
      constructor
      · intro eq
        have same := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at same
        exact same
      · intro eq; rw [eq]
    simp [pc, dispatchPC, Branch.taken, test, BitVec.add_assoc]
  · rw [a.start, r.cursor.payload, BitVec.add_comm, BitVec.add_assoc, payloadStart, wireAddr, BitVec.ofNat_add]
  · rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · rw [a.slot, a.start, a.width]; rfl

end Discv5.ENRDecode.RISCV64
