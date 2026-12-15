import ImportedProofs.Discv5ENRDecode.RISCV64.FlagStore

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

open Crypto.ARM64.Imported (canRead_write64)

theorem Readable.store64 {m : Memory} {r : Crypto.Baseline.Region} (rd : Readable m r) (a x : Addr) :
    Readable (m.write64 a x) r :=
  ⟨rd.valid, fun p hp => canRead_write64 _ _ _ _ _ (rd.reads p hp)⟩

structure Updated (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (u : CPU) (p : Plan) (v : CPU) : Prop where
  path : Follows linked u p v
  image : Reading linked s input rows v
  indices : Indices u v
  mask : v.reg 26#5 = u.reg 26#5
  outside : WritesOutput s u v
  read : Readable v.mem (outputBuffer s)
  next : v.pc = linkedAddress linked + 814#64

theorem Reading.set524 (r : Reading linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (perm : SamePermission s u) (reads : Readable u.mem (outputBuffer s))
    (pc : u.pc = linkedAddress linked + 524#64) :
    let v := Block.at524.out linked u
    Updated linked s input rows u (plan524 linked s) v ∧
      v.mem = setFlag s u.mem 1#64 := by
  have read := b.read_output reads 120 (by decide) (by decide)
  have write := b.write_output perm 120 (by decide) (by decide)
  have out := r.cursor.output
  have run := ready524 r.image pc (by rw [out]; exact read)
    (by rw [out]; exact write)
  obtain ⟨next, mem, _⟩ := values524 linked u
  rw [out] at mem
  have frame := b.flag_frame 1#64 mem
  refine ⟨⟨run.follows rfl ?_, ⟨run.loaded, r.cursor.at524 linked, frame.table b enough r.data⟩,
    ⟨kept524 linked u 23 (by decide),
    kept524 linked u 24 (by decide),
    kept524 linked u 25 (by decide)⟩, kept524 linked u 26 (by decide), frame, ?_, ?_⟩, mem⟩
  · rw [trace524, pc, out]; simp [plan524, BitVec.add_assoc]
  · rw [mem]; exact reads.store64 _ _
  · rw [next, pc, BitVec.add_assoc]; rfl

theorem Reading.set646 (r : Reading linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (perm : SamePermission s u) (reads : Readable u.mem (outputBuffer s))
    (pc : u.pc = linkedAddress linked + 646#64) :
    let v := Block.at646.out linked u
    Updated linked s input rows u (plan646 linked s) v ∧
      v.mem = setFlag s u.mem 4#64 := by
  have read := b.read_output reads 120 (by decide) (by decide)
  have write := b.write_output perm 120 (by decide) (by decide)
  have out := r.cursor.output
  have run := ready646 r.image pc (by rw [out]; exact read)
    (by rw [out]; exact write)
  obtain ⟨next, mem, _⟩ := values646 linked u
  rw [out] at mem
  have frame := b.flag_frame 4#64 mem
  refine ⟨⟨run.follows rfl ?_, ⟨run.loaded, r.cursor.at646 linked, frame.table b enough r.data⟩,
    ⟨kept646 linked u 23 (by decide),
    kept646 linked u 24 (by decide),
    kept646 linked u 25 (by decide)⟩, kept646 linked u 26 (by decide), frame, ?_, ?_⟩, mem⟩
  · rw [trace646, pc, out]; simp [plan646, BitVec.add_assoc]
  · rw [mem]; exact reads.store64 _ _
  · rw [next, pc, BitVec.add_assoc]; rfl

theorem Reading.set602 (r : Reading linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (perm : SamePermission s u) (reads : Readable u.mem (outputBuffer s))
    (pc : u.pc = linkedAddress linked + 602#64) :
    let v := Block.at602.out linked u
    Updated linked s input rows u (plan602 linked s) v ∧
      v.mem = setPort s u.mem 88 2#64 (u.reg 10#5) := by
  have read := b.read_output reads 120 (by decide) (by decide)
  have write := b.write_output perm 120 (by decide) (by decide)
  have out := r.cursor.output
  have run := ready602 r.image pc
    (by rw [out]; exact b.write_output perm 88 (by decide) (by decide))
    (by
      rw [out]
      simp only [Access.permitted, Bool.and_eq_true] at read ⊢
      exact ⟨read.1, canRead_write64 _ _ _ _ _ read.2⟩)
    (by rw [out, Access.permitted, write64_preserves_write]; exact write)
  obtain ⟨next, mem, _⟩ := values602 linked u
  rw [out] at mem
  have frame := b.port_frame 88 2#64 (u.reg 10#5) (by decide) mem
  refine ⟨⟨run.follows rfl ?_, ⟨run.loaded, r.cursor.at602 linked, frame.table b enough r.data⟩,
    ⟨kept602 linked u 23 (by decide),
    kept602 linked u 24 (by decide),
    kept602 linked u 25 (by decide)⟩, kept602 linked u 26 (by decide), frame, ?_, ?_⟩, mem⟩
  · rw [trace602, pc, out]; simp [plan602, BitVec.add_assoc]
  · rw [mem]; exact (reads.store64 _ _).store64 _ _
  · rw [next, pc, BitVec.add_assoc]; rfl

theorem Reading.set734 (r : Reading linked s input rows u)
    (b : Buffers s input size) (enough : 10240 ≤ size)
    (perm : SamePermission s u) (reads : Readable u.mem (outputBuffer s))
    (pc : u.pc = linkedAddress linked + 734#64) :
    let v := Block.at734.out linked u
    Updated linked s input rows u (plan734 linked s) v ∧
      v.mem = setPort s u.mem 112 8#64 (u.reg 10#5) := by
  have read := b.read_output reads 120 (by decide) (by decide)
  have write := b.write_output perm 120 (by decide) (by decide)
  have out := r.cursor.output
  have run := ready734 r.image pc
    (by rw [out]; exact b.write_output perm 112 (by decide) (by decide))
    (by
      rw [out]
      simp only [Access.permitted, Bool.and_eq_true] at read ⊢
      exact ⟨read.1, canRead_write64 _ _ _ _ _ read.2⟩)
    (by rw [out, Access.permitted, write64_preserves_write]; exact write)
  obtain ⟨next, mem, _⟩ := values734 linked u
  rw [out] at mem
  have frame := b.port_frame 112 8#64 (u.reg 10#5) (by decide) mem
  refine ⟨⟨run.follows rfl ?_, ⟨run.loaded, r.cursor.at734 linked, frame.table b enough r.data⟩,
    ⟨kept734 linked u 23 (by decide),
    kept734 linked u 24 (by decide),
    kept734 linked u 25 (by decide)⟩, kept734 linked u 26 (by decide), frame, ?_, ?_⟩, mem⟩
  · rw [trace734, pc, out]; simp [plan734, BitVec.add_assoc]
  · rw [mem]; exact (reads.store64 _ _).store64 _ _
  · rw [next, pc, BitVec.add_assoc]; rfl

end Discv5.ENRDecode.RISCV64
