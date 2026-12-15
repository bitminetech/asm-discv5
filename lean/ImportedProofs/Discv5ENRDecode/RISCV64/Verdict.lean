import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyState
import ImportedProofs.Discv5ENRDecode.RISCV64.VerdictBlocks

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

theorem Cursor.at990 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at990.out linked u) input rows := by
  apply c.keep
  intro r hr
  exact kept990 linked u r

theorem Cursor.at992 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at992.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept992 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at1000 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at1000.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept1000 linked u r ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan990 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 990#64) 2⟩

def plan992 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 992#64) 4 ++ [.read (scratchPtr s 472) .double]) ++
    fetchGranules (linkedAddress linked + 996#64) 4⟩

def plan1000 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 1000#64) 2 ++
    fetchGranules (linkedAddress linked + 1002#64) 2⟩

theorem ScanState.verdict_read (st : ScanState linked s input rows u) (b : Buffers s input size)
    (enough : 10240 ≤ size) :
    (Access.read (u.reg 18#5 + 472#64) .double).permitted u.mem = true := by
  rw [st.reading.cursor.scratch]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ b.scratch.valid
    (fun p hit => st.permissions p (b.scratch.reads p hit)) 472 8 (by change 472 + 8 ≤ size; omega)⟩
  have align := b.arguments 11 (by decide)
  rw [BitVec.toNat_add]
  change ((s.reg 11).toNat + 472) % 2^64 % 8 = 0
  omega

theorem ScanState.test_status (st : ScanState linked s input rows u)
    (pc : u.pc = linkedAddress linked + 990#64) :
    let v := Block.at990.out linked u
    Follows linked u (plan990 linked) v ∧ ScanState linked s input rows v ∧ v.mem = u.mem ∧
    v.pc = if u.reg 10#5 = 0#64 then linkedAddress linked + 992#64 else linkedAddress linked + 1004#64 := by
  have run := ready990 st.reading.image pc
  obtain ⟨next, mem⟩ := values990 linked u
  refine ⟨run.follows rfl ?_, st.same (st.reading.next run (st.reading.cursor.at990 linked) mem) mem,
    mem, ?_⟩
  · rw [trace990, pc]; rfl
  · rw [next, pc]
    by_cases zero : u.reg 10#5 = 0#64 <;> simp [zero, Branch.taken, BitVec.add_assoc]

theorem ScanState.test_bit (st : ScanState linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (pc : u.pc = linkedAddress linked + 992#64) :
    let v := Block.at992.out linked u
    Follows linked u (plan992 linked s) v ∧ ScanState linked s input rows v ∧ v.mem = u.mem ∧
    v.pc = if u.mem.read64 (scratchPtr s 472) = 0#64 then linkedAddress linked + 1004#64
      else linkedAddress linked + 1000#64 := by
  have run := ready992 st.reading.image pc (st.verdict_read b enough)
  obtain ⟨next, mem, _⟩ := values992 linked u
  refine ⟨run.follows rfl ?_, st.same (st.reading.next run (st.reading.cursor.at992 linked) mem) mem,
    mem, ?_⟩
  · rw [trace992, pc, st.reading.cursor.scratch]; simp [plan992, scratchPtr, BitVec.add_assoc]
  · rw [next, pc, st.reading.cursor.scratch]
    simp [Branch.taken, scratchPtr, BitVec.add_assoc]

theorem ScanState.accept (st : ScanState linked s input rows u)
    (pc : u.pc = linkedAddress linked + 1000#64) :
    let v := Block.at1000.out linked u
    Follows linked u (plan1000 linked) v ∧ ScanState linked s input rows v ∧ v.mem = u.mem ∧
      v.pc = linkedAddress linked + 1006#64 ∧ v.reg 10#5 = 0#64 := by
  have run := ready1000 st.reading.image pc
  obtain ⟨next, mem, status⟩ := values1000 linked u
  refine ⟨run.follows rfl ?_, st.same (st.reading.next run (st.reading.cursor.at1000 linked) mem) mem,
    mem, ?_, status⟩
  · rw [trace1000, pc]; simp [plan1000, BitVec.add_assoc]
  · rw [next, pc, BitVec.add_assoc]; rfl

end Discv5.ENRDecode.RISCV64
