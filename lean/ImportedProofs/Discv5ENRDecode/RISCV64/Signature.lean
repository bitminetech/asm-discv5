import ImportedProofs.Discv5ENRDecode.RISCV64.Cursor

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

variable {s u v : CPU} {linked : LinkedImage} {rows : Array Record} {size : Nat} {input : ByteList}

structure Reading (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) (u : CPU) : Prop where
  image : Resident linked u
  cursor : Cursor s u input rows
  data : Table s u rows

theorem Reading.next (r : Reading linked s input rows u) {b : Block}
    (run : Executed linked u b v) (cursor : Cursor s v input rows) (mem : v.mem = u.mem) :
    Reading linked s input rows v :=
  ⟨run.loaded, cursor, r.data.keep mem⟩

theorem read_root (p : Parsed linked s input size u)
    (decoded : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) :
    let a := Block.at102.out linked u
    let b := Block.at106.out linked a
    LocalRun linked u 8 (Block.at102.trace linked u ++ Block.at106.trace linked a) b ∧
    Reading linked s input rows b ∧ b.mem = u.mem ∧
    b.pc = (if (recordAt rows 0).kind = .list then linkedAddress linked + 132#64
      else linkedAddress linked + 1004#64) := by
  obtain ⟨pc, items, formed⟩ := p.accepted decoded
  have a := parser_branch p
  obtain ⟨_, regs, mem⟩ := parser_branch_shape linked u
  have fixed : Fixed s (Block.at102.out linked u) input :=
    ⟨(regs 2).trans p.frame.stack, (regs 9).trans p.record, (regs 18).trans p.scratch,
      (regs 19).trans p.output, (regs 20).trans p.payload⟩
  have data := (show Table s u rows from ⟨items, p.table⟩).keep mem
  have b := data.root_grants fixed a.loaded pc
  obtain ⟨next, cursor, stable⟩ := data.root_shape formed.nonempty fixed pc
  exact ⟨a.run.thenRun b.run, ⟨b.loaded, cursor, data.keep stable⟩, stable.trans mem, next⟩

theorem Reading.sig_count (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 132#64) :
    let v := Block.at132.out linked u
    Executed linked u .at132 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.pc = (if 1 < rows.size then linkedAddress linked + 138#64 else linkedAddress linked + 1004#64) := by
  have run := ready132 r.image pc
  obtain ⟨next, mem, _⟩ := values132 linked u
  refine ⟨run, r.next run (r.cursor.at132 linked) mem, mem, next.trans ?_⟩
  have eq : Branch.taken .geu 1#64 (u.reg 22#5) = true ↔ rows.size ≤ 1 :=
    r.data.bound_branch r.cursor 1 (by decide)
  simp only [eq, pc, BitVec.add_assoc]
  split <;> split <;> first | rfl | omega

theorem Reading.sig_kind (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 138#64) (hi : 1 < rows.size) :
    let v := Block.at138.out linked u
    Executed linked u .at138 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 28#5 = rowBase s 1 ∧
    v.pc = (if (recordAt rows 1).kind = .bytes then linkedAddress linked + 152#64
      else linkedAddress linked + 1004#64) := by
  have eq : u.reg 21#5 + 32#64 = rowBase s 1 := by rw [r.cursor.first]; exact row_address s 1
  have run := ready138 r.image pc (by rw [eq]; exact r.data.row_tag hi)
  obtain ⟨next, mem, _, _, row⟩ := values138 linked u
  refine ⟨run, r.next run (r.cursor.at138 linked) mem, mem, row.trans eq, next.trans ?_⟩
  rw [eq, r.data.tag hi]
  simp [pc, tag_bytes, BitVec.add_assoc]

theorem Reading.sig_length (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 152#64) (hi : 1 < rows.size)
    (row : u.reg 28#5 = rowBase s 1) :
    let v := Block.at152.out linked u
    Executed linked u .at152 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 28#5 = rowBase s 1 ∧
    v.pc = (if (recordAt rows 1).length = 64 then linkedAddress linked + 164#64
      else linkedAddress linked + 1004#64) := by
  have run := ready152 r.image pc (by rw [row]; exact r.data.field hi 16 (by decide) (by decide))
  obtain ⟨next, mem, _⟩ := values152 linked u
  refine ⟨run, r.next run (r.cursor.at152 linked) mem, mem,
    (kept152 linked u 28 (by decide) (by decide)).trans row, next.trans ?_⟩
  have eq : BitVec.ofNat 64 (recordAt rows 1).length = 64#64 ↔ (recordAt rows 1).length = 64 := by
    constructor
    · intro h
      have n := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (r.data.length_fits hi)] at n
      exact n
    · intro h; rw [h]
  rw [row, r.data.length hi]
  simp only [Branch.taken, bne_iff_ne, ne_eq, eq, ite_not, pc, BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.RISCV64
