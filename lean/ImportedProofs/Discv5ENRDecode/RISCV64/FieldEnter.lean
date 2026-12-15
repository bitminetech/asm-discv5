import ImportedProofs.Discv5ENRDecode.RISCV64.FieldCopy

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

theorem Reading.enter512 (r : Reading linked s input rows u)
    (f : FieldAt linked s u input key value) (b : Buffers s input size)
    (length : value.length = 4) (pc : u.pc = linkedAddress linked + 512#64) :
    let child := callState linked 520 (Block.at512.out linked u)
    Follows linked u (plan512 linked +++ jalPlan linked 520) child ∧
      Reading linked s input rows child ∧ ScanKept u child ∧
      MoveArgs linked 520 (payloadStart s input value) (fieldPtr s 80) 4 child := by
  have run := ready512 r.image pc
  obtain ⟨next, mem, ptr, src, len⟩ := values512 linked u
  have first : Follows linked u (plan512 linked) (Block.at512.out linked u) := by
    apply run.follows rfl
    rw [trace512, pc]; simp [plan512, BitVec.add_assoc]
  have saved : ScanKept u (Block.at512.out linked u) :=
    ⟨mem, kept512 linked u 23 (by decide) (by decide) (by decide),
    kept512 linked u 24 (by decide) (by decide) (by decide),
    kept512 linked u 25 (by decide) (by decide) (by decide),
    kept512 linked u 26 (by decide) (by decide) (by decide)⟩
  have there := r.next run (r.cursor.at512 linked) mem
  have callpc : (Block.at512.out linked u).pc = callPC linked 520 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  have fit := f.valFit
  rw [length] at fit
  rw [r.cursor.output] at ptr
  obtain ⟨last, child, kept, args⟩ := there.move_call (slot := 80)
    (show MoveSite 520 from .inl rfl) callpc b fit (by decide) ptr (src.trans f.ptr) len
  exact ⟨first.thenPath last, child, saved.trans kept, args⟩

theorem Reading.enter634 (r : Reading linked s input rows u)
    (f : FieldAt linked s u input key value) (b : Buffers s input size)
    (length : value.length = 16) (pc : u.pc = linkedAddress linked + 634#64) :
    let child := callState linked 642 (Block.at634.out linked u)
    Follows linked u (plan634 linked +++ jalPlan linked 642) child ∧
      Reading linked s input rows child ∧ ScanKept u child ∧
      MoveArgs linked 642 (payloadStart s input value) (fieldPtr s 96) 16 child := by
  have run := ready634 r.image pc
  obtain ⟨next, mem, ptr, src, len⟩ := values634 linked u
  have first : Follows linked u (plan634 linked) (Block.at634.out linked u) := by
    apply run.follows rfl
    rw [trace634, pc]; simp [plan634, BitVec.add_assoc]
  have saved : ScanKept u (Block.at634.out linked u) :=
    ⟨mem, kept634 linked u 23 (by decide) (by decide) (by decide),
    kept634 linked u 24 (by decide) (by decide) (by decide),
    kept634 linked u 25 (by decide) (by decide) (by decide),
    kept634 linked u 26 (by decide) (by decide) (by decide)⟩
  have there := r.next run (r.cursor.at634 linked) mem
  have callpc : (Block.at634.out linked u).pc = callPC linked 642 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  have fit := f.valFit
  rw [length] at fit
  rw [r.cursor.output] at ptr
  obtain ⟨last, child, kept, args⟩ := there.move_call (slot := 96)
    (show MoveSite 642 from .inr (.inl rfl)) callpc b fit (by decide) ptr (src.trans f.ptr) len
  exact ⟨first.thenPath last, child, saved.trans kept, args⟩

theorem Reading.enter796 (r : Reading linked s input rows u)
    (f : FieldAt linked s u input key value) (b : Buffers s input size)
    (length : value.length = 33) (pc : u.pc = linkedAddress linked + 796#64) :
    let child := callState linked 806 (Block.at796.out linked u)
    Follows linked u (plan796 linked +++ jalPlan linked 806) child ∧
      Reading linked s input rows child ∧ ScanKept u child ∧
      MoveArgs linked 806 (payloadStart s input value) (fieldPtr s 32) 33 child := by
  have run := ready796 r.image pc
  obtain ⟨next, mem, ptr, src, len⟩ := values796 linked u
  have first : Follows linked u (plan796 linked) (Block.at796.out linked u) := by
    apply run.follows rfl
    rw [trace796, pc]; simp [plan796, BitVec.add_assoc]
  have saved : ScanKept u (Block.at796.out linked u) :=
    ⟨mem, kept796 linked u 23 (by decide) (by decide) (by decide),
    kept796 linked u 24 (by decide) (by decide) (by decide),
    kept796 linked u 25 (by decide) (by decide) (by decide),
    kept796 linked u 26 (by decide) (by decide) (by decide)⟩
  have there := r.next run (r.cursor.at796 linked) mem
  have callpc : (Block.at796.out linked u).pc = callPC linked 806 := by
    rw [next, pc, BitVec.add_assoc]; rfl
  have fit := f.valFit
  rw [length] at fit
  rw [r.cursor.output] at ptr
  obtain ⟨last, child, kept, args⟩ := there.move_call (slot := 32)
    (show MoveSite 806 from .inr (.inr (.inl rfl))) callpc b fit (by decide) ptr (src.trans f.ptr) len
  exact ⟨first.thenPath last, child, saved.trans kept, args⟩

end Discv5.ENRDecode.RISCV64
