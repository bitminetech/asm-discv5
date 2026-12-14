import ImportedProofs.Discv5ENRDecode.RISCV64.PairAccess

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

def plan334 (linked : LinkedImage) (s : CPU) (n i : Nat) : Plan :=
  ⟨15, fetchGranules (linkedAddress linked + 334#64) 4 ++
    fetchGranules (linkedAddress linked + 338#64) 2 ++
    fetchGranules (linkedAddress linked + 340#64) 2 ++
    fetchGranules (linkedAddress linked + 342#64) 4 ++
    fetchGranules (linkedAddress linked + 346#64) 4 ++
    fetchGranules (linkedAddress linked + 350#64) 2 ++
    fetchGranules (linkedAddress linked + 352#64) 4 ++
    (fetchGranules (linkedAddress linked + 356#64) 4 ++ [.write (pairBase s n) .word]) ++
    (fetchGranules (linkedAddress linked + 360#64) 4 ++ [.write (pairBase s n + 4#64) .word]) ++
    (fetchGranules (linkedAddress linked + 364#64) 4 ++ [.read (rowBase s i) .double]) ++
    (fetchGranules (linkedAddress linked + 368#64) 4 ++ [.write (pairBase s n + 16#64) .word]) ++
    (fetchGranules (linkedAddress linked + 372#64) 4 ++ [.read (rowBase s i + 8#64) .double]) ++
    (fetchGranules (linkedAddress linked + 376#64) 4 ++ [.read (rowBase s i + 16#64) .double]) ++
    fetchGranules (linkedAddress linked + 380#64) 2 ++
    fetchGranules (linkedAddress linked + 382#64) 4⟩

structure ValueArgs (s u : CPU) (n : Nat) (value : Record) : Prop where
  start : u.reg 6#5 = BitVec.ofNat 64 value.offset
  width : u.reg 7#5 = BitVec.ofNat 64 value.length
  slot : u.reg 16#5 = pairBase s n

theorem Reading.write_head (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 334#64) (b : Buffers s input size) (enough : 10240 ≤ size)
    (perm : SamePermission s u) (args : PairArgs s u input key n i) (small : n < 128) (hi : i < rows.size) :
    let v := Block.at334.out linked u
    let val := recordAt rows i
    Follows linked u (plan334 linked s n i) v ∧ Reading linked s input rows v ∧
    v.mem = putKind u.mem (pairBase s n) key val ∧ ValueArgs s v n val ∧
    v.pc = if val.kind = .bytes then linkedAddress linked + 420#64 else linkedAddress linked + 386#64 := by
  let val := recordAt rows i
  let p := pairBase s n
  have head := (b.key_frame small u.mem key).table b enough small r.data
  have tail := (b.kind_frame small u.mem key val).table b enough small r.data
  have tag : (putKey u.mem p key).read64 (rowBase s i) = rowTag val := head.tag hi
  have off : (putKind u.mem p key val).read64 (rowBase s i + 8#64) = BitVec.ofNat 64 val.offset :=
    tail.offset hi
  have len : (putKind u.mem p key val).read64 (rowBase s i + 16#64) = BitVec.ofNat 64 val.length :=
    tail.length hi
  have dest := args.target r.cursor
  have row := args.row r.cursor (hi.trans r.data.total_fits)
  have run := r.write_ready pc b perm args small hi
  obtain ⟨next, mem, _, x, y, slot, _, _⟩ := values334 linked u
  unfold p putKind putKey at off len
  unfold p putKey at tag
  simp only [dest, row, args.offset r.cursor, args.width, tag] at next mem x y
  have same : (Block.at334.out linked u).mem = putKind u.mem (pairBase s n) key val := mem
  refine ⟨run.follows rfl ?_, ⟨run.loaded, r.cursor.at334 linked, tail.keep same⟩, same,
    ⟨x.trans off, y.trans len, slot.trans dest⟩, next.trans ?_⟩
  · rw [trace334, pc, dest, row]
    simp [plan334, BitVec.add_assoc]
  · simp [rowTag, Branch.taken, pc, BitVec.add_assoc, val]

end Discv5.ENRDecode.RISCV64
