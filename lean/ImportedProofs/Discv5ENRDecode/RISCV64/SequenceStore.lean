import ImportedProofs.Discv5ENRDecode.RISCV64.PairStart
import ImportedProofs.Discv5ENRDecode.RISCV64.OutputFrame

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

theorem Cursor.at222 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at222.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept222 linked u r ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at234 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at234.out linked u) input rows := by
  apply c.keep
  intro r hr
  exact kept234 linked u r

theorem Cursor.at238 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at238.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept238 linked u r ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Cursor.at254 (c : Cursor s u input rows) (linked : LinkedImage) :
    Cursor s (Block.at254.out linked u) input rows := by
  apply c.keep
  intro r hr
  refine kept254 linked u r ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def plan222 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨5, (fetchGranules (linkedAddress linked + 222#64) 4 ++ [.write (s.reg 12 + 72#64) .double]) ++
    fetchGranules (linkedAddress linked + 226#64) 2 ++
    fetchGranules (linkedAddress linked + 228#64) 2 ++
    fetchGranules (linkedAddress linked + 230#64) 2 ++
    fetchGranules (linkedAddress linked + 232#64) 2⟩

def plan234 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 234#64) 4⟩

structure ScanStart (linked : LinkedImage) (s u : CPU) (input : ByteList) (rows : Array Record) : Prop where
  reading : Reading linked s input rows u
  wire : Wire s u input
  frame : ExitFrame s u
  pc : u.pc = linkedAddress linked + 234#64
  index : u.reg 23#5 = 3#64
  previous : u.reg 24#5 = 0#64
  identity : u.reg 25#5 = 0#64
  publicKey : u.reg 26#5 = 0#64
  seq : (u.mem.read64 (s.reg 12 + 72#64)).toNat = sequenceNumber input.bytes rows

theorem Reading.publish (r : Reading linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size) (pc : u.pc = linkedAddress linked + 222#64)
    (w : Wire s u input) (f : ExitFrame s u) (perm : SamePermission s u)
    (value : (u.reg 10#5).toNat = sequenceNumber input.bytes rows) :
    let v := Block.at222.out linked u
    Follows linked u (plan222 linked s) v ∧ ScanStart linked s v input rows ∧
      v.mem = u.mem.write64 (s.reg 12 + 72#64) (u.reg 10#5) := by
  have run := ready222 r.image pc (by rw [r.cursor.output]; exact b.write_output perm 72 (by decide) (by decide))
  obtain ⟨next, mem, idx, prev, id, key⟩ := values222 linked u
  rw [r.cursor.output] at mem
  have cur := r.cursor.at222 linked
  have frame := b.write_output_frame 72 _ (by decide) mem
  refine ⟨run.follows rfl ?_, ⟨⟨run.loaded, cur, frame.table b enough r.data⟩, frame.wire b w,
    frame.exit b f cur.stack, ?_, idx, prev, id, key, ?_⟩, mem⟩
  · rw [trace222, pc, r.cursor.output]
    simp [plan222, BitVec.add_assoc]
  · rw [next, pc, BitVec.add_assoc]; rfl
  · rw [mem, read64_write64]
    exact value

end Discv5.ENRDecode.RISCV64
