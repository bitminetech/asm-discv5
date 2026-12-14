import ImportedProofs.Discv5ENRDecode.RISCV64.KeyGate
import ImportedProofs.Discv5ENRDecode.RISCV64.PairBounds
import ImportedProofs.Discv5ENRDecode.RowGeometry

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

variable {i n : Nat}

theorem Buffers.key_live (b : Buffers s input size)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) (later : i + 1 < rows.size) :
    payloadStart s input (recordAt rows i) ≠ 0#64 := by
  have inside := decodedNonlastOffset parsed i later
  obtain ⟨_, _, _, fit⟩ := b.inputLayout
  have low : 24 ≤ input.offset := b.inputLayout.1
  have valid : (s.reg 10).toNat + input.size ≤ 2^64 := b.record.valid
  intro eq
  have zero := congrArg BitVec.toNat eq
  rw [payloadStart, wireAddr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : input.offset + (recordAt rows i).offset < 2^64),
    Nat.mod_eq_of_lt (by omega : (s.reg 10).toNat + (input.offset + (recordAt rows i).offset) < 2^64)] at zero
  change _ = (0 : Nat) at zero
  omega

theorem Cursor.at314 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at314.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept314 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at326 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at326.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept326 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan314 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨4, fetchGranules (linkedAddress linked + 314#64) 2 ++
    (fetchGranules (linkedAddress linked + 316#64) 2 ++ [.write (frameBase s + 112#64) .double]) ++
    fetchGranules (linkedAddress linked + 318#64) 4 ++
    fetchGranules (linkedAddress linked + 322#64) 4⟩

def plan326 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 326#64) 4 ++
    fetchGranules (linkedAddress linked + 330#64) 4⟩

def savedLength (s : CPU) (m : Memory) (key : Record) :=
  m.write64 (frameBase s + 112#64) (BitVec.ofNat 64 key.length)

theorem Reading.pair_limit (r : Reading linked s input rows u) (b : Buffers s input size)
    (enough : 10240 ≤ size) (perms : SamePermission s u) (pc : u.pc = linkedAddress linked + 314#64)
    (count : u.reg 25#5 = BitVec.ofNat 64 n) (small : n ≤ 128) (args : KeyArguments s u input key) :
    let v := Block.at314.out linked u
    Follows linked u (plan314 linked s) v ∧ Reading linked s input rows v ∧
    v.mem = savedLength s u.mem key ∧ v.reg 24#5 = payloadStart s input key ∧
    v.pc = if n < 128 then linkedAddress linked + 326#64 else linkedAddress linked + 1004#64 := by
  have run := ready314 r.image pc (by rw [r.cursor.stack]; exact b.local_write perms 112 (by decide) (by decide))
  obtain ⟨next, mem, _, prev⟩ := values314 linked u
  rw [r.cursor.stack, args.width] at mem
  have table := r.data.local_store b enough 112 _ (by decide) mem
  refine ⟨run.follows rfl ?_, ⟨run.loaded, r.cursor.at314 linked, table⟩, mem, prev.trans args.ptr, next.trans ?_⟩
  · rw [trace314, pc, r.cursor.stack]; simp [plan314, BitVec.add_assoc]
  · simp only [Branch.taken, BitVec.ult_eq_decide, count, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2^64 by omega), pc, BitVec.add_assoc]
    change (if (!decide (n < 128)) = true then _ else _) = _
    by_cases lt : n < 128 <;> simp [lt]

theorem Reading.value_test (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 326#64) (idx : u.reg 23#5 = BitVec.ofNat 64 i)
    (hi : i < rows.size) :
    let v := Block.at326.out linked u
    Follows linked u (plan326 linked) v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 29#5 = BitVec.ofNat 64 (i + 1) ∧
    v.pc = if i + 1 < rows.size then linkedAddress linked + 334#64 else linkedAddress linked + 1004#64 := by
  have run := ready326 r.image pc
  obtain ⟨next, mem, pos⟩ := values326 linked u
  have eq : u.reg 23#5 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [idx, BitVec.ofNat_add]
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at326 linked) mem, mem, pos.trans eq, next.trans ?_⟩
  · rw [trace326, pc]; simp [plan326, BitVec.add_assoc]
  · rw [eq]
    simp only [r.data.bound_branch r.cursor (i + 1) (Nat.lt_of_le_of_lt hi r.data.total_fits),
      pc, BitVec.add_assoc]
    split <;> split <;> first | rfl | omega

end Discv5.ENRDecode.RISCV64
