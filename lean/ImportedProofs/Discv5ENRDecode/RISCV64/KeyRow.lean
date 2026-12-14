import ImportedProofs.Discv5ENRDecode.RISCV64.SequenceStore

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

variable {i : Nat}

def payloadStart (s : CPU) (input : ByteList) (row : Record) := wireAddr s input row.offset

theorem Reading.scan_test (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 234#64) (idx : u.reg 23#5 = BitVec.ofNat 64 i)
    (fit : i < 2^64) :
    let v := Block.at234.out linked u
    Follows linked u (plan234 linked) v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 23#5 = BitVec.ofNat 64 i ∧
    v.pc = (if i < rows.size then linkedAddress linked + 238#64 else linkedAddress linked + 836#64) := by
  have run := ready234 r.image pc
  obtain ⟨next, mem⟩ := values234 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at234 linked) mem, mem,
    (kept234 linked u _).trans idx, next.trans ?_⟩
  · rw [trace234, pc]; rfl
  · rw [idx]
    simp only [r.data.bound_branch r.cursor i fit, pc, BitVec.add_assoc]
    split <;> split <;> first | rfl | omega

theorem shifted_row (c : Cursor s u input rows) (idx : u.reg 23#5 = BitVec.ofNat 64 i)
    (fit : i < 2^64) :
    (u.reg 23#5 <<< 5) + u.reg 21#5 = rowBase s i := by
  rw [idx, c.first, BitVec.add_comm, ← row_address s i]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm i]

def plan238 (linked : LinkedImage) (s : CPU) (i : Nat) : Plan :=
  ⟨5, fetchGranules (linkedAddress linked + 238#64) 4 ++
    fetchGranules (linkedAddress linked + 242#64) 2 ++
    (fetchGranules (linkedAddress linked + 244#64) 4 ++ [.read (rowBase s i) .double]) ++
    fetchGranules (linkedAddress linked + 248#64) 2 ++ fetchGranules (linkedAddress linked + 250#64) 4⟩

theorem Reading.key_kind (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 238#64) (idx : u.reg 23#5 = BitVec.ofNat 64 i)
    (hi : i < rows.size) :
    let v := Block.at238.out linked u
    Follows linked u (plan238 linked s i) v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 28#5 = rowBase s i ∧
    v.pc = (if (recordAt rows i).kind = .bytes then linkedAddress linked + 254#64
      else linkedAddress linked + 1004#64) := by
  have eq := shifted_row r.cursor idx (hi.trans r.data.total_fits)
  have run := ready238 r.image pc (by rw [eq]; exact r.data.row_tag hi)
  obtain ⟨next, mem, _, _, row⟩ := values238 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at238 linked) mem, mem, row.trans eq, next.trans ?_⟩
  · rw [trace238, pc, eq]
    simp [plan238, BitVec.add_assoc]
  · rw [eq, r.data.tag hi]
    simp [pc, tag_bytes, BitVec.add_assoc]

def plan254 (linked : LinkedImage) (s : CPU) (i : Nat) : Plan :=
  ⟨4, (fetchGranules (linkedAddress linked + 254#64) 4 ++ [.read (rowBase s i + 8#64) .double]) ++
    fetchGranules (linkedAddress linked + 258#64) 2 ++
    (fetchGranules (linkedAddress linked + 260#64) 4 ++ [.read (rowBase s i + 16#64) .double]) ++
    fetchGranules (linkedAddress linked + 264#64) 4⟩

theorem Reading.key_slice (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 254#64) (hi : i < rows.size) (row : u.reg 28#5 = rowBase s i) :
    let v := Block.at254.out linked u
    Follows linked u (plan254 linked s i) v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 30#5 = payloadStart s input (recordAt rows i) ∧
    v.reg 31#5 = BitVec.ofNat 64 (recordAt rows i).length ∧
    v.pc = (if u.reg 24#5 = 0#64 then linkedAddress linked + 314#64 else linkedAddress linked + 268#64) := by
  have run := ready254 r.image pc (by rw [row]; exact r.data.field hi 8 (by decide) (by decide))
    (by rw [row]; exact r.data.field hi 16 (by decide) (by decide))
  obtain ⟨next, mem, ptr, len⟩ := values254 linked u
  refine ⟨run.follows rfl ?_, r.next run (r.cursor.at254 linked) mem, mem, ?_, ?_, next.trans ?_⟩
  · rw [trace254, pc, row]; simp [plan254, BitVec.add_assoc]
  · rw [ptr, row, r.data.offset hi, r.cursor.payload, BitVec.add_comm, BitVec.add_assoc,
      payloadStart, wireAddr, BitVec.ofNat_add]
  · rw [len, row, r.data.length hi]
  · simp [pc, Branch.taken, BitVec.add_assoc]

end Discv5.ENRDecode.RISCV64
