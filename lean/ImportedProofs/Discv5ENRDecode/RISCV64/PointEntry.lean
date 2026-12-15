import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointScan
import ImportedProofs.Discv5ENRDecode.RISCV64.PointBlocks

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  read32_of_cells entry_read64_cells read8_of_cell)
open Portable (PairOutputRows pairRowWords)

variable {size j k len width : Nat} {m' m'' : Memory} {pairs : List (ByteArray × Item)}

variable {u v : CPU} {linked : LinkedImage} {record : Enr} {point : ByteArray}

theorem Cursor.at842 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at842.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept842 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at858 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at858.out linked u) input rows := by
  apply c.keep
  intro r hr
  exact kept858 linked u r

theorem Cursor.at860 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at860.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept860 linked u r ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan842 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨3, (fetchGranules (linkedAddress linked + 842#64) 4 ++ [.write (s.reg 12 + 128#64) .double]) ++
    fetchGranules (linkedAddress linked + 846#64) 4 ++
    fetchGranules (linkedAddress linked + 850#64) 4⟩

def plan858 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 858#64) 2⟩

def plan860 (linked : LinkedImage) : Plan :=
  ⟨4, fetchGranules (linkedAddress linked + 860#64) 4 ++
    fetchGranules (linkedAddress linked + 864#64) 4 ++
    fetchGranules (linkedAddress linked + 868#64) 2 ++
    fetchGranules (linkedAddress linked + 870#64) 2⟩


def counted (s : CPU) (m : Memory) (record : Enr) :=
  m.write64 (fieldPtr s 128) (BitVec.ofNat 64 record.pairs.length)

def pointEntry (linked : LinkedImage) (v : CPU) :=
  callState linked 854 (Block.at842.out linked v)

theorem Scanned.point_call (scan : Scanned linked s u v input rows)
    (res : ScanResult s v input rows u.mem record point) (b : Buffers s input size)
    (enough : 10240 ≤ size) (perm : SamePermission s v) :
    let child := pointEntry linked v
    Follows linked v (plan842 linked s +++ jalPlan linked 854) child ∧
      ScanState linked s input rows child ∧ child.mem = counted s v.mem record ∧
      child.pc = decompressAddress linked ∧ child.reg 1 = resumePC linked 854 ∧
      child.reg 10 = fieldPtr s 32 ∧ child.reg 11 = s.reg 11 + 376#64 ∧
      publishedKey s child.mem = point.data.toList ∧ signatureRow s child.mem = rowBase s 1 ∧
      child.mem.read64 (fieldPtr s 128) = BitVec.ofNat 64 record.pairs.length := by
  have r := scan.state.reading
  have run := ready842 r.image scan.pc (by rw [r.cursor.output]; exact b.write_output perm 128 (by decide) (by decide))
  obtain ⟨next, mem, src, dst⟩ := values842 linked v
  rw [r.cursor.output, res.count] at mem
  have frame := b.write_output_frame 128 _ (by decide) mem
  have rd : Reading linked s input rows (Block.at842.out linked v) :=
    ⟨run.loaded, r.cursor.at842 linked, frame.table b enough r.data⟩
  have st := scan.state.output b rd frame (by rw [mem]; exact scan.state.reads.store64 _ _)
  have path : Follows linked v (plan842 linked s) (Block.at842.out linked v) := by
    apply run.follows rfl
    rw [trace842, scan.pc, r.cursor.output]; simp [plan842, BitVec.add_assoc]
  have pc : (Block.at842.out linked v).pc = callPC linked 854 := by
    rw [next, scan.pc, BitVec.add_assoc]; rfl
  obtain ⟨dest, link, keep, same⟩ := call_state linked 854 (Block.at842.out linked v)
  have held := b.hold_word (j := 32) (len := 33) (k := 128) (by decide) (by decide) (by decide)
    v.mem (BitVec.ofNat 64 record.pairs.length)
  refine ⟨path.thenPath (call_run rd.image (by decide) pc).1, st.same (rd.call _) same,
    same.trans mem, dest, link, (keep 10 (by decide)).trans (src.trans ?_),
    (keep 11 (by decide)).trans (dst.trans ?_), ?_, ?_, ?_⟩
  · rw [r.cursor.output]; rfl
  · rw [r.cursor.scratch]
  · exact (show publishedKey s (pointEntry linked v).mem = publishedKey s (counted s v.mem record) from
      congrArg (publishedKey s) (same.trans mem)).trans (held.bytes.trans res.key)
  · exact (congrArg (signatureRow s) (same.trans mem)).trans
      ((b.row_word (j := 128) _ _ (by decide)).trans res.signature)
  · dsimp only [pointEntry]; rw [same, mem, fieldPtr, read64_write64]

end Discv5.ENRDecode.RISCV64
