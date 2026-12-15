import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderState
import ImportedProofs.Discv5ENRDecode.RISCV64.DigestBlocks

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

theorem Cursor.at938 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at938.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept938 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at948 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at948.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept948 linked u r ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at970 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at970.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept970 linked u r ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan938 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 938#64) 4 ++
    fetchGranules (linkedAddress linked + 942#64) 2⟩

def plan948 (linked : LinkedImage) : Plan :=
  ⟨5, fetchGranules (linkedAddress linked + 948#64) 4 ++
    fetchGranules (linkedAddress linked + 952#64) 4 ++
    fetchGranules (linkedAddress linked + 956#64) 4 ++
    fetchGranules (linkedAddress linked + 960#64) 4 ++
    fetchGranules (linkedAddress linked + 964#64) 2⟩

def plan970 (linked : LinkedImage) : Plan :=
  ⟨4, fetchGranules (linkedAddress linked + 970#64) 4 ++
    fetchGranules (linkedAddress linked + 974#64) 4 ++
    fetchGranules (linkedAddress linked + 978#64) 4 ++
    fetchGranules (linkedAddress linked + 982#64) 4⟩

def suffixEntry (linked : LinkedImage) (u : CPU) := callState linked 944 (Block.at938.out linked u)

def suffixPlan (linked : LinkedImage) := plan938 linked +++ jalPlan linked 944

theorem suffix_space {wire : ByteArray} (small : wire.size ≤ 300) :
    suffixSlot wire rows + contentSize wire rows ≤ 376 := by
  have h := signed_bound (rows := rows) small
  unfold signedSize at h
  unfold suffixSlot
  omega

theorem AfterHeader.enter (h : AfterHeader linked s u input rows)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : acceptedPrefix input.bytes rows) (small : input.bytes.size ≤ 300) :
    let child := suffixEntry linked u
    Follows linked u (suffixPlan linked) child ∧
      ScanState linked s input rows child ∧ child.mem = u.mem ∧
      MoveArgs linked 944 (wireAddr s input (contentStart rows))
        (scratchPtr s (suffixSlot input.bytes rows)) (contentSize input.bytes rows) child := by
  have r := h.state.reading
  have run := ready938 r.image h.pc
  obtain ⟨next, mem, src, len⟩ := values938 linked u
  have path : Follows linked u (plan938 linked) (Block.at938.out linked u) := by
    apply run.follows rfl
    rw [trace938, h.pc]; simp [plan938, BitVec.add_assoc]
  have rd := r.next run (r.cursor.at938 linked) mem
  have atCall : (Block.at938.out linked u).pc = callPC linked 944 := by
    rw [next, h.pc, BitVec.add_assoc]; rfl
  have fromPtr : (Block.at938.out linked u).reg 11 = wireAddr s input (contentStart rows) := by
    apply src.trans
    rw [r.cursor.payload, h.first, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  obtain ⟨last, child, args⟩ := (h.state.same rd mem).copy_scratch b enough (by unfold MoveSite; decide)
    atCall (j := contentStart rows) (slotIndex := suffixSlot input.bytes rows)
    (n := contentSize input.bytes rows) (content_extent parsed shape).le (suffix_space small)
    ((kept938 linked u 10 (by decide) (by decide)).trans h.ptr) fromPtr (len.trans h.count)
  exact ⟨path.thenPath last, child, (call_state linked 944 _).2.2.2.trans mem, args⟩

end Discv5.ENRDecode.RISCV64
