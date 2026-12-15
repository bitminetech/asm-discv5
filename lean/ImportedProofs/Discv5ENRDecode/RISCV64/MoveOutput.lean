import ImportedProofs.Discv5ENRDecode.RISCV64.MoveRun
import ImportedProofs.Discv5ENRDecode.RISCV64.FlagRun
import ImportedProofs.Discv5ENRDecode.RISCV64.PortEntry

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


variable {value key : Record} {site n : Nat} {t : CPU}

open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Discv5.Baseline (Region)
variable {src dst : Addr} {slot : Nat}

def fieldPtr (s : CPU) (slot : Nat) := s.reg 12 + BitVec.ofNat 64 slot

theorem Buffers.field_inside (b : Buffers s input size) (fit : slot + n ≤ 3208)
    (a : Addr) (hit : (Region.mk (fieldPtr s slot) n).Contains a) :
    (outputBuffer s).Contains a :=
  regionSlice_inside _ slot n b.output.valid fit a hit

theorem WritesOutput.resident (h : WritesOutput s u v) (b : Buffers s input size)
    (entry : Resident linked s) (image : Resident linked u) (perm : SamePermission u v) :
    Resident linked v := by
  refine ⟨?_, (sameExec perm _ _).trans image.executable⟩
  intro i hi
  have inside : i < fetchExtent := by rw [image_extent] at hi; exact hi
  have exec := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) _ _).mp entry.executable i inside
  have away : ¬(outputBuffer s).Contains (linkedAddress linked + BitVec.ofNat 64 i) :=
    fun hit => write_excludes_exec _ (b.output.writes _ hit) exec
  exact (Crypto.ARM64.Imported.read8_of_cell _ (h _ away)).trans (image.loaded i hi)

theorem MoveEffect.cursor (e : MoveEffect linked site src dst n u v)
    (c : Cursor s u input rows) : Cursor s v input rows := by
  apply c.keep
  intro r hr
  refine e.kept r ?_ ?_ ?_ ?_
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem MoveEffect.indices (e : MoveEffect linked site src dst n u v) : Indices u v :=
  ⟨e.kept  23 (by decide) (by decide) (by decide) (by decide),
    e.kept  24 (by decide) (by decide) (by decide) (by decide),
    e.kept  25 (by decide) (by decide) (by decide) (by decide)⟩

theorem MoveEffect.permissions (e : MoveEffect linked site src dst n u v) : SamePermission u v := by
  intro a
  rw [e.mem]
  exact (moved_perms a).symm

theorem MoveEffect.field (e : MoveEffect linked site src (fieldPtr s slot) n u v)
    (b : Buffers s input size) (fit : slot + n ≤ 3208)
    (reads : Readable u.mem (outputBuffer s)) :
    WritesOutput s u v ∧ Readable v.mem (outputBuffer s) := by
  rw [WritesOutput, e.mem]
  exact ⟨fun a away => moved_outside a (fun hit => away (b.field_inside fit a hit)),
    reads.valid, fun a hit => moved_read a (reads.reads a hit)⟩

theorem Reading.after_move (r : Reading linked s input rows u)
    (e : MoveEffect linked site src (fieldPtr s slot) n u v)
    (b : Buffers s input size) (enough : 10240 ≤ size) (fit : slot + n ≤ 3208)
    (reads : Readable u.mem (outputBuffer s)) (entry : Resident linked s) :
    Reading linked s input rows v ∧ WritesOutput s u v ∧ Readable v.mem (outputBuffer s) := by
  obtain ⟨frame, access⟩ := e.field b fit reads
  exact ⟨⟨frame.resident b entry r.image e.permissions, e.cursor r.cursor,
    frame.table b enough r.data⟩, frame, access⟩

end Discv5.ENRDecode.RISCV64
