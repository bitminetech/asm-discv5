import ImportedProofs.Discv5ENRDecode.RISCV64.Slot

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

def seqPointer (s : CPU) (input : ByteList) (rows : Array Record) : Addr :=
  BitVec.ofNat 64 (recordAt rows 2).offset + (s.reg 10 + BitVec.ofNat 64 input.offset)

def savedSignature (s : CPU) (rowsMem : Memory) :=
  rowsMem.write64 (frameBase s + 120#64) (rowBase s 1)

theorem Reading.seq_count (r : Reading linked s input rows u) (pc : u.pc = linkedAddress linked + 164#64)
    (sig : u.reg 28#5 = rowBase s 1) (perm : SamePermission s u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (frame : ExitFrame s u) :
    let v := Block.at164.out linked u
    Executed linked u .at164 v ∧ Reading linked s input rows v ∧ v.mem = savedSignature s u.mem ∧
    ExitFrame s v ∧
    v.pc = (if 2 < rows.size then linkedAddress linked + 172#64 else linkedAddress linked + 1004#64) := by
  have run := ready164 r.image pc (by rw [r.cursor.stack]; exact b.local_write perm 120 (by decide) (by decide))
  obtain ⟨next, mem, _⟩ := values164 linked u
  rw [r.cursor.stack, sig] at mem
  have table := r.data.local_store b enough 120 (rowBase s 1) (by decide) mem
  have exit := frame.store (kept164 linked u 2 (by decide)) 120 (rowBase s 1) (by decide) mem
  refine ⟨run, ⟨run.loaded, r.cursor.at164 linked, table⟩, mem, exit, next.trans ?_⟩
  have eq : Branch.taken .geu 2#64 (u.reg 22#5) = true ↔ rows.size ≤ 2 :=
    r.data.bound_branch r.cursor 2 (by decide)
  simp only [eq, pc, BitVec.add_assoc]
  split <;> split <;> first | rfl | omega

theorem Reading.seq_kind (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 172#64) (hi : 2 < rows.size) :
    let v := Block.at172.out linked u
    Executed linked u .at172 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 28#5 = rowBase s 2 ∧
    v.pc = (if (recordAt rows 2).kind = .bytes then linkedAddress linked + 186#64
      else linkedAddress linked + 1004#64) := by
  have eq : u.reg 21#5 + 64#64 = rowBase s 2 := by rw [r.cursor.first]; exact row_address s 2
  have run := ready172 r.image pc (by rw [eq]; exact r.data.row_tag hi)
  obtain ⟨next, mem, _, _, row⟩ := values172 linked u
  refine ⟨run, r.next run (r.cursor.at172 linked) mem, mem, row.trans eq, next.trans ?_⟩
  rw [eq, r.data.tag hi]
  simp [pc, tag_bytes, BitVec.add_assoc]

theorem Reading.seq_length (r : Reading linked s input rows u)
    (pc : u.pc = linkedAddress linked + 186#64) (hi : 2 < rows.size)
    (row : u.reg 28#5 = rowBase s 2) :
    let v := Block.at186.out linked u
    Executed linked u .at186 v ∧ Reading linked s input rows v ∧ v.mem = u.mem ∧
    v.reg 6#5 = seqPointer s input rows ∧ v.reg 7#5 = BitVec.ofNat 64 (recordAt rows 2).length ∧
    v.pc = (if (recordAt rows 2).length ≤ 8 then linkedAddress linked + 202#64
      else linkedAddress linked + 1004#64) := by
  have run := ready186 r.image pc (by rw [row]; exact r.data.field hi 8 (by decide) (by decide))
    (by rw [row]; exact r.data.field hi 16 (by decide) (by decide))
  obtain ⟨next, mem, _, ptr, len⟩ := values186 linked u
  rw [row, r.data.offset hi, r.cursor.payload] at ptr
  rw [row, r.data.length hi] at next len
  refine ⟨run, r.next run (r.cursor.at186 linked) mem, mem, ptr, len, next.trans ?_⟩
  simp only [Branch.taken, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (r.data.length_fits hi), pc, BitVec.add_assoc]
  change (if 8 < (recordAt rows 2).length then _ else _) = _
  split <;> split <;> first | rfl | omega

end Discv5.ENRDecode.RISCV64
