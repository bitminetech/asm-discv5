import Proofs.Discv5EntrySetX86_64Memory
import Proofs.Discv5EntrySetX86_64Copy

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (writeBytes_frame readBytes_length)

def Span (r : Region) (p : Address) (width : Nat) : Prop :=
  ∀ j < width, r.Contains (p+BitVec.ofNat 64 j)

def piece (r : Region) (off n : Nat) : Region := ⟨r.base+BitVec.ofNat 64 off,n⟩

theorem piece_valid {r : Region} (valid : r.Valid) {off n : Nat}
    (fit : off+n ≤ r.size) (start : off < r.size) : (piece r off n).Valid := by
  change r.base.toNat+r.size ≤ 2^64 at valid
  change (r.base+BitVec.ofNat 64 off).toNat+n ≤ 2^64
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat+off < 2^64)]
  omega

theorem piece_span {r : Region} (valid : r.Valid) {off n : Nat} (fit : off+n ≤ r.size) :
    Span r (piece r off n).base n := by
  intro j hj
  change r.Contains (r.base+BitVec.ofNat 64 off+BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem contained_span {r : Region} (valid : r.Valid) {a : Address} (inside : r.Contains a) :
    ∃ j < r.size, a = r.base + BitVec.ofNat 64 j := by
  change r.base.toNat+r.size ≤ 2^64 at valid
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat+r.size at inside
  refine ⟨a.toNat-r.base.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.toNat-r.base.toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat+(a.toNat-r.base.toNat) < 2^64)]
  omega

theorem piece_subset {r : Region} (valid : r.Valid) {off n : Nat} (fit : off+n ≤ r.size)
    (start : off < r.size) {a : Address} (inside : (piece r off n).Contains a) : r.Contains a := by
  obtain ⟨j,small,rfl⟩ := contained_span (piece_valid valid fit start) inside
  exact piece_span valid fit j small

def slotPiece (s : Cpu) (i off n : Nat) : Region := piece (table s) (8+i*slotSize+off) n

theorem slot_base_eq (s : Cpu) (i off n : Nat) :
    (slotPiece s i off n).base = slotAddress s i+BitVec.ofNat 64 off := by
  change stateAddress s + BitVec.ofNat 64 countOffset + BitVec.ofNat 64 (8+i*slotSize+off) =
    stateAddress s + BitVec.ofNat 64 entriesOffset + BitVec.ofNat 64 (i*slotSize) + BitVec.ofNat 64 off
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  simp [countOffset,entriesOffset,Nat.add_assoc]
  omega

theorem slot_extent {s : Cpu} {off n i : Nat} (iFit : i < capacity) (fit : off+n ≤ slotSize) :
    8+i*slotSize+off+n ≤ (table s).size := by
  change 8+i*96+off+n ≤ 8+16*96
  change i < 16 at iFit
  change off+n ≤ 96 at fit
  omega

theorem slot_valid {g : Grants} {s : Cpu} (entry : Entry g s) {i off n : Nat}
    (iFit : i < capacity) (fit : off+n ≤ slotSize) (nonempty : off < slotSize) :
    (slotPiece s i off n).Valid := by
  apply piece_valid (entry.readValid (table s) (by simp [readRegions])) (slot_extent iFit fit)
  change 8+i*96+off < 8+16*96
  change i < 16 at iFit
  change off < 96 at nonempty
  omega

theorem slot_subset {g : Grants} {s : Cpu} (entry : Entry g s) {i off n : Nat}
    (iFit : i < capacity) (fit : off+n ≤ slotSize) (nonempty : off < slotSize) :
    ∀ a, (slotPiece s i off n).Contains a → (table s).Contains a := by
  intro a hit
  obtain ⟨j,valid,rfl⟩ := contained_span (slot_valid entry iFit fit nonempty) hit
  exact piece_span (entry.readValid (table s) (by simp [readRegions])) (slot_extent iFit fit) j valid

structure DataFrame (s : Cpu) (m : Mem) : Prop where
  exterior : ∀ a, ¬(stack s).Contains a → ¬(table s).Contains a → m.read a = s.mem.read a

theorem DataFrame.caller {g : Grants} {s : Cpu} {m : Mem} (datum : DataFrame s m)
    (entry : Entry g s) : ImageLoaded s.rip m := by
  have equal : memoryImage s.rip m = memoryImage s.rip s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (datum.exterior _ (fun h => entry.stackApart (callerCode s) (by simp) _ h inside)
      (fun h => entry.tableApart (callerCode s) (by simp) _ h inside))
  exact equal.trans entry.callerImage

theorem DataFrame.copy {g : Grants} {s : Cpu} {m : Mem} (datum : DataFrame s m)
    (entry : Entry g s) : Discv5.Copy.X86_64.ImageLoaded (copyTarget s.rip) m := by
  have equal : Discv5.Copy.X86_64.memoryImage (copyTarget s.rip) m =
      Discv5.Copy.X86_64.memoryImage (copyTarget s.rip) s.mem := by
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := offset_in (entry.textValid (copyCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (datum.exterior _ (fun h => entry.stackApart (copyCode s) (by simp) _ h inside)
      (fun h => entry.tableApart (copyCode s) (by simp) _ h inside))
  exact equal.trans entry.copyImage

theorem DataFrame.store {s : Cpu} {m : Mem} (frame : DataFrame s m)
    (p value : Address) (n : Nat) (within : Span (stack s) p n ∨ Span (table s) p n) :
    DataFrame s (m.writeN p value n) := by
  constructor
  intro a hs ht
  rw [writeN_outside,frame.exterior _ hs ht]
  intro j hj same
  rcases within with stack | table
  · exact hs (same.symm ▸ stack j hj)
  · exact ht (same.symm ▸ table j hj)

theorem DataFrame.copyWrite {s : Cpu} {m : Mem} (frame : DataFrame s m)
    (p : Address) (bytes : List (BitVec 8)) (within : Span (table s) p bytes.length) :
    DataFrame s (Discv5.Copy.X86_64.writeBytes m p bytes) := by
  constructor
  intro a hs ht
  rw [writeBytes_frame,frame.exterior _ hs ht]
  intro j hj same
  exact ht (same.symm ▸ within j hj)

end Discv5.EntrySet.X86_64
