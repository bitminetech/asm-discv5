import Proofs.Discv5EntrySetRISCV64Shift
import Requirements.Discv5EntrySetRISCV64

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)
open Discv5.ChallengeFind.RISCV64 (patch_word_byte)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

def lengthStores (p : Placement) (initial s : Machine) (i : Nat) : Machine :=
  Discv5.StoreBE.RISCV64.patchRAM
    (Discv5.StoreBE.RISCV64.patchRAM s (p.physical (slotAddress initial i))
      (BitVec.ofNat 8 (keyLoan initial).size))
    (p.physical (slotAddress initial i + 1#64)) (BitVec.ofNat 8 (valueLoan initial).size)

theorem table_byte_separate {p : Placement} {initial : Machine} {base a b : Address}
    (entry : Entry p initial base) (dest : (table initial).Contains a)
    (allowed : Readable initial b ∨ Writable initial b) (different : a ≠ b) :
    (p.physical b).toNat ≠ (p.physical a).toNat := by
  intro same
  have ne := entry.platform.backingSeparate a b different ⟨table initial,by simp [writeRegions],dest⟩ allowed
  exact ne (BitVec.eq_of_toNat_eq same).symm

theorem slot_offsets_different {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i x y : Nat} (fit : i < 16) (hx : x < 96) (hy : y < 96) (ne : x ≠ y) :
    slotAddress s i + BitVec.ofNat 64 x ≠ slotAddress s i + BitVec.ofNat 64 y := by
  intro eq
  have eqs := congrArg BitVec.toNat ((BitVec.add_right_inj (slotAddress s i)).mp eq)
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show x < 2^64 by omega),
    Nat.mod_eq_of_lt (show y < 2^64 by omega)] at eqs
  exact ne eqs

theorem lengthStores_outside {p : Placement} {initial s : Machine} {base a : Address} {i : Nat}
    (entry : Entry p initial base) (fit : i < 16) (allowed : Readable initial a ∨ Writable initial a)
    (away0 : a ≠ slotAddress initial i) (away1 : a ≠ slotAddress initial i + 1#64) :
    (lengthStores p initial s i).mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]? := by
  have first : (table initial).Contains (slotAddress initial i) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96))
  have second : (table initial).Contains (slotAddress initial i + 1#64) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96))
  unfold lengthStores
  rw [Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ (table_byte_separate entry second allowed away1.symm),
    Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ (table_byte_separate entry first allowed away0.symm)]

theorem lengthStores_keySize {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (fit : i < 16) :
    (view p (lengthStores p initial s i)).byteAt (slotAddress initial i) = BitVec.ofNat 8 (keyLoan initial).size := by
  have first : (table initial).Contains (slotAddress initial i) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96))
  have second : (table initial).Contains (slotAddress initial i + 1#64) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96))
  have ne : slotAddress initial i + 1#64 ≠ slotAddress initial i := by
    simpa using slot_offsets_different entry (i := i) (x := 1) (y := 0) fit (by decide) (by decide) (by decide)
  change ((lengthStores p initial s i).mem[(p.physical (slotAddress initial i)).toNat]?).getD 0 = _
  unfold lengthStores
  rw [Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ (table_byte_separate entry second (.inl ⟨table initial,by simp [readRegions],first⟩) ne),
    Discv5.StoreBE.RISCV64.patchRAM_at]
  rfl

theorem lengthStores_valueSize {p : Placement} {initial s : Machine} {i : Nat} :
    (view p (lengthStores p initial s i)).byteAt (slotAddress initial i + 1#64) = BitVec.ofNat 8 (valueLoan initial).size := by
  change ((lengthStores p initial s i).mem[(p.physical (slotAddress initial i + 1#64)).toNat]?).getD 0 = _
  unfold lengthStores
  rw [Discv5.StoreBE.RISCV64.patchRAM_at]
  rfl

theorem slice_contains_offset {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i start n off : Nat} (fit : i < 16) (startFit : start < 96)
    (bounded : start+n ≤ 96) (offFit : off < 96) :
    (⟨slotAddress s i + BitVec.ofNat 64 start,n⟩ : Region).Contains
      (slotAddress s i + BitVec.ofNat 64 off) ↔ start ≤ off ∧ off < start+n := by
  have valid := slot_valid entry fit
  change (slotAddress s i).toNat + 96 ≤ 2^64 at valid
  have offsetNat (j : Nat) (inside : j < 96) :
      (slotAddress s i + BitVec.ofNat 64 j).toNat = (slotAddress s i).toNat+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (slotAddress s i).toNat+j < 2^64 by omega)]
  change (slotAddress s i + BitVec.ofNat 64 start).toNat ≤ (slotAddress s i + BitVec.ofNat 64 off).toNat ∧
    (slotAddress s i + BitVec.ofNat 64 off).toNat < (slotAddress s i + BitVec.ofNat 64 start).toNat+n ↔ _
  rw [offsetNat start startFit,offsetNat off offFit]
  omega

theorem update_outside_table {p : Placement} {initial s stored mid copied t : Machine}
    {base a : Address} {i : Nat} (entry : Entry p initial base) (fit : i < 16)
    (stores : stored.mem = (lengthStores p initial s i).mem)
    (keyFrame : ∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → mid.mem[(p.physical a).toNat]? = stored.mem[(p.physical a).toNat]?)
    (valueFrame : ∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → copied.mem[(p.physical a).toNat]? = mid.mem[(p.physical a).toNat]?)
    (memory : t.mem = copied.mem) (away : ¬(table initial).Contains a)
    (allowed : Readable initial a ∨ Writable initial a) :
    t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]? := by
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have keySlice := slot_slice entry (i := i) (off := 8) (n := (keyLoan initial).size) fit (by decide) (by omega)
  have valueSlice := slot_slice entry (i := i) (off := 24) (n := (valueLoan initial).size) fit (by decide) (by omega)
  have keyAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a :=
    fun hit => away (slot_in_table entry fit a (keySlice.2 a hit))
  have valueAway : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a :=
    fun hit => away (slot_in_table entry fit a (valueSlice.2 a hit))
  have first : (table initial).Contains (slotAddress initial i) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96))
  have second : (table initial).Contains (slotAddress initial i + 1#64) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96))
  have diff0 : a ≠ slotAddress initial i := fun eq => away (eq ▸ first)
  have diff1 : a ≠ slotAddress initial i + 1#64 := fun eq => away (eq ▸ second)
  rw [memory,valueFrame a valueAway allowed,keyFrame a keyAway allowed,stores]
  exact lengthStores_outside entry fit allowed diff0 diff1

set_option maxHeartbeats 200000 in
theorem update_lengths {p : Placement} {initial s stored mid copied t : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (fit : i < 16)
    (stores : stored.mem = (lengthStores p initial s i).mem)
    (keyFrame : ∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → mid.mem[(p.physical a).toNat]? = stored.mem[(p.physical a).toNat]?)
    (valueFrame : ∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → copied.mem[(p.physical a).toNat]? = mid.mem[(p.physical a).toNat]?)
    (memory : t.mem = copied.mem) :
    (view p t).byteAt (slotAddress initial i) = BitVec.ofNat 8 (keyLoan initial).size ∧
    (view p t).byteAt (slotAddress initial i + 1#64) = BitVec.ofNat 8 (valueLoan initial).size := by
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have same (off : Nat) (small : off < 2) :
      (view p t).byteAt (slotAddress initial i + BitVec.ofNat 64 off) =
        (view p (lengthStores p initial s i)).byteAt (slotAddress initial i + BitVec.ofNat 64 off) := by
    have inside : (slotRegion initial i).Contains (slotAddress initial i + BitVec.ofNat 64 off) :=
      offset_in_region (slot_valid entry fit) (show off < 96 by omega)
    have readable : Readable initial (slotAddress initial i + BitVec.ofNat 64 off) := slot_readable entry fit inside
    have keyAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains
        (slotAddress initial i + BitVec.ofNat 64 off) := by
      intro hit
      have h := (slice_contains_offset (i := i) (start := 8) (n := (keyLoan initial).size) (off := off)
        entry fit (by decide) (by omega) (by omega)).mp hit
      omega
    have valueAway : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains
        (slotAddress initial i + BitVec.ofNat 64 off) := by
      intro hit
      have h := (slice_contains_offset (i := i) (start := 24) (n := (valueLoan initial).size) (off := off)
        entry fit (by decide) (by omega) (by omega)).mp hit
      omega
    change (t.mem[(p.physical (slotAddress initial i + BitVec.ofNat 64 off)).toNat]?).getD 0 = _
    rw [memory,valueFrame _ valueAway (.inl readable),keyFrame _ keyAway (.inl readable),stores]
    rfl
  constructor
  · have same0 := same 0 (by decide)
    simp only [BitVec.add_zero] at same0
    exact same0.trans (lengthStores_keySize (s := s) entry fit)
  · exact (same 1 (by decide)).trans (lengthStores_valueSize (p := p) (initial := initial) (s := s) (i := i))

theorem loan_stores_unchanged {p : Placement} {initial s stored : Machine} {base a : Address} {i : Nat} {r : Region}
    (entry : Entry p initial base) (fit : i < 16) (member : r ∈ [keyLoan initial,valueLoan initial])
    (inside : r.Contains a) (stores : stored.mem = (lengthStores p initial s i).mem) :
    (view p stored).byteAt a = (view p s).byteAt a := by
  have readable : Readable initial a := ⟨r,by
    simp only [readRegions,List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    exact Or.inr (Or.inr member),inside⟩
  have tableMember : r ∈ [keyLoan initial,valueLoan initial,callerCode base,copyCode base] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    exact member.elim Or.inl (fun h => Or.inr (Or.inl h))
  have away : ¬(table initial).Contains a := fun hit => entry.tableApart r tableMember a hit inside
  have first : (table initial).Contains (slotAddress initial i) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96))
  have second : (table initial).Contains (slotAddress initial i + 1#64) :=
    slot_in_table entry fit _ (by simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96))
  have diff0 : a ≠ slotAddress initial i := fun eq => away (eq ▸ first)
  have diff1 : a ≠ slotAddress initial i + 1#64 := fun eq => away (eq ▸ second)
  change (stored.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [stores,lengthStores_outside entry fit (.inl readable) diff0 diff1]

theorem update_key_bytes {p : Placement} {initial s stored mid copied t : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (fit : i < 16)
    (stores : stored.mem = (lengthStores p initial s i).mem)
    (keyWrite : ∀ k < (keyLoan initial).size, (view p mid).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
      (view p stored).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k))
    (valueFrame : ∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → copied.mem[(p.physical a).toNat]? = mid.mem[(p.physical a).toNat]?)
    (memory : t.mem = copied.mem) :
    ∀ k < (keyLoan initial).size, (view p t).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
      (view p s).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k) := by
  intro k inKey
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have address : slotAddress initial i + 8#64 + BitVec.ofNat 64 k = slotAddress initial i + BitVec.ofNat 64 (8+k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside : (slotRegion initial i).Contains (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := by
    rw [address]
    exact offset_in_region (slot_valid entry fit) (show 8+k < 96 by omega)
  have readable : Readable initial (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := slot_readable entry fit inside
  have away : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains
      (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := by
    rw [address]
    intro hit
    have h := (slice_contains_offset (i := i) (start := 24) (n := (valueLoan initial).size) (off := 8+k)
      entry fit (by decide) (by omega) (by omega)).mp hit
    omega
  have sourceInside : (keyLoan initial).Contains ((keyLoan initial).base + BitVec.ofNat 64 k) :=
    offset_in_region (entry.readValid _ (by simp [readRegions])) inKey
  have sourceSame := loan_stores_unchanged entry fit (r := keyLoan initial) (by simp) sourceInside stores
  have finalSame : (view p t).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
      (view p mid).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) := by
    change (t.mem[(p.physical (slotAddress initial i + 8#64 + BitVec.ofNat 64 k)).toNat]?).getD 0 =
      (mid.mem[(p.physical (slotAddress initial i + 8#64 + BitVec.ofNat 64 k)).toNat]?).getD 0
    rw [memory,valueFrame _ away (.inl readable)]
  exact finalSame.trans ((keyWrite k inKey).trans sourceSame)

theorem update_value_bytes {p : Placement} {initial s stored mid copied t : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (fit : i < 16)
    (stores : stored.mem = (lengthStores p initial s i).mem)
    (keyFrame : ∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → mid.mem[(p.physical a).toNat]? = stored.mem[(p.physical a).toNat]?)
    (valueWrite : ∀ k < (valueLoan initial).size, (view p copied).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
      (view p mid).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k))
    (memory : t.mem = copied.mem) :
    ∀ k < (valueLoan initial).size, (view p t).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
      (view p s).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k) := by
  intro k inValue
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have keySlice := slot_slice entry (i := i) (off := 8) (n := (keyLoan initial).size) fit (by decide) (by omega)
  have sourceInside : (valueLoan initial).Contains ((valueLoan initial).base + BitVec.ofNat 64 k) :=
    offset_in_region (entry.readValid _ (by simp [readRegions])) inValue
  have sourceAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains
      ((valueLoan initial).base + BitVec.ofNat 64 k) := by
    intro hit
    exact entry.tableApart (valueLoan initial) (by simp) _ (slot_in_table entry fit _ (keySlice.2 _ hit)) sourceInside
  have readable : Readable initial ((valueLoan initial).base + BitVec.ofNat 64 k) :=
    ⟨valueLoan initial,by simp [readRegions],sourceInside⟩
  have sourceSame : (view p mid).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k) =
      (view p stored).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k) := by
    change (mid.mem[(p.physical ((valueLoan initial).base + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
    rw [keyFrame _ sourceAway (.inl readable)]
    rfl
  have storedSame := loan_stores_unchanged entry fit (r := valueLoan initial) (by simp) sourceInside stores
  have finalSame : (view p t).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
      (view p copied).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) := by
    change (t.mem[(p.physical (slotAddress initial i + 24#64 + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
    rw [memory]
    rfl
  exact finalSame.trans ((valueWrite k inValue).trans (sourceSame.trans storedSame))

theorem update_outside_payload {p : Placement} {initial s stored mid copied t : Machine}
    {base a : Address} {i : Nat} (entry : Entry p initial base) (fit : i < 16)
    (stores : stored.mem = (lengthStores p initial s i).mem)
    (keyFrame : ∀ a, ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → mid.mem[(p.physical a).toNat]? = stored.mem[(p.physical a).toNat]?)
    (valueFrame : ∀ a, ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
      (Readable initial a ∨ Writable initial a) → copied.mem[(p.physical a).toNat]? = mid.mem[(p.physical a).toNat]?)
    (memory : t.mem = copied.mem) (allowed : Readable initial a ∨ Writable initial a)
    (first : a ≠ slotAddress initial i) (second : a ≠ slotAddress initial i + 1#64)
    (keyAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a)
    (valueAway : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a) :
    t.mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]? := by
  rw [memory,valueFrame a valueAway allowed,keyFrame a keyAway allowed,stores]
  exact lengthStores_outside entry fit allowed first second

structure Installed (p : Placement) (initial before after : Machine) (i : Nat) : Prop where
  keySize : (view p after).byteAt (slotAddress initial i) = BitVec.ofNat 8 (keyLoan initial).size
  valueSize : (view p after).byteAt (slotAddress initial i + 1#64) = BitVec.ofNat 8 (valueLoan initial).size
  key : ∀ k < (keyLoan initial).size, (view p after).byteAt (slotAddress initial i + 8#64 + BitVec.ofNat 64 k) =
    (view p before).byteAt ((keyLoan initial).base + BitVec.ofNat 64 k)
  value : ∀ k < (valueLoan initial).size, (view p after).byteAt (slotAddress initial i + 24#64 + BitVec.ofNat 64 k) =
    (view p before).byteAt ((valueLoan initial).base + BitVec.ofNat 64 k)
  outside : ∀ a, (Readable initial a ∨ Writable initial a) → a ≠ slotAddress initial i →
    a ≠ slotAddress initial i + 1#64 →
    ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a →
    ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a →
    after.mem[(p.physical a).toNat]? = before.mem[(p.physical a).toNat]?

theorem update_installed {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace t, Replay base (Discv5.LogDistance.RISCV64.link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (Discv5.LogDistance.RISCV64.link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ j < 13, Discv5.Bucket.RISCV64.savedGpr t j = Discv5.Bucket.RISCV64.savedGpr initial j) ∧
      Installed p initial s t i ∧ trace.length = 7*((keyLoan initial).size+(valueLoan initial).size)+35 := by
  obtain ⟨trace,stored,mid,copied,t,run,frame,pc,result,sp,saved,stores,keyWrite,valueWrite,keyFrame,valueFrame,memory,length⟩ :=
    update_success entry checked start fit
  have storeEq : stored.mem = (lengthStores p initial s i).mem := stores
  obtain ⟨keySize,valueSize⟩ := update_lengths entry fit storeEq keyFrame valueFrame memory
  refine ⟨trace,t,run,frame,pc,result,sp,saved,⟨keySize,valueSize,?_,?_,?_⟩,length⟩
  · exact update_key_bytes entry fit storeEq keyWrite valueFrame memory
  · exact update_value_bytes entry fit storeEq keyFrame valueWrite memory
  · intro a allowed first second keyAway valueAway
    exact update_outside_payload entry fit storeEq keyFrame valueFrame memory allowed first second keyAway valueAway

theorem installed_reference_entry {p : Placement} {initial before after : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (effect : Installed p initial before after i)
    (loans : ∀ a, (keyLoan initial).Contains a ∨ (valueLoan initial).Contains a →
      (view p before).byteAt a = (view p initial).byteAt a) :
    readSlot p initial after i = input p initial := by
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have keyLength : (slotByte p initial after i 0).toNat = (keyLoan initial).size := by
    simp only [slotByte,BitVec.add_zero,effect.keySize]
    change (BitVec.ofNat 8 (keyLoan initial).size).toNat = _
    simp [Nat.mod_eq_of_lt (show (keyLoan initial).size < 256 by omega)]
  have valueLength : (slotByte p initial after i 1).toNat = (valueLoan initial).size := by
    simp only [slotByte,effect.valueSize]
    change (BitVec.ofNat 8 (valueLoan initial).size).toNat = _
    simp [Nat.mod_eq_of_lt (show (valueLoan initial).size < 256 by omega)]
  have keys : bytes p after (slotAddress initial i + BitVec.ofNat 64 keyOffset) (keyLoan initial).size =
      bytes p initial (keyLoan initial).base (keyLoan initial).size := by
    unfold bytes
    apply List.map_congr_left
    intro k member
    have fit : k < (keyLoan initial).size := List.mem_range.mp member
    have own : (keyLoan initial).Contains ((keyLoan initial).base + BitVec.ofNat 64 k) :=
      offset_in_region (entry.readValid _ (by simp [readRegions])) fit
    apply congrArg UInt8.ofBitVec
    simpa [keyOffset] using (effect.key k fit).trans (loans _ (.inl own))
  have values : bytes p after (slotAddress initial i + BitVec.ofNat 64 valueOffset) (valueLoan initial).size =
      bytes p initial (valueLoan initial).base (valueLoan initial).size := by
    unfold bytes
    apply List.map_congr_left
    intro k member
    have fit : k < (valueLoan initial).size := List.mem_range.mp member
    have own : (valueLoan initial).Contains ((valueLoan initial).base + BitVec.ofNat 64 k) :=
      offset_in_region (entry.readValid _ (by simp [readRegions])) fit
    apply congrArg UInt8.ofBitVec
    simpa [valueOffset] using (effect.value k fit).trans (loans _ (.inr own))
  simp [readSlot,input,keyLength,valueLength,keys,values]

theorem installed_other_slots {p : Placement} {initial before after : Machine} {base : Address} {i j off : Nat}
    (entry : Entry p initial base) (effect : Installed p initial before after i)
    (fi : i < 16) (fj : j < 16) (distinct : i ≠ j) (bound : off < 96) :
    slotByte p initial after j off = slotByte p initial before j off := by
  let addr := slotAddress initial j + BitVec.ofNat 64 off
  have own : (slotRegion initial j).Contains addr := offset_in_region (slot_valid entry fj) bound
  have apart := slots_disjoint entry fi fj distinct
  have away : ¬(slotRegion initial i).Contains addr := fun hit => apart addr hit own
  have readable : Readable initial addr := slot_readable entry fj own
  have first : (slotRegion initial i).Contains (slotAddress initial i) := by
    simpa using offset_in_region (slot_valid entry fi) (i := 0) (by decide : 0 < 96)
  have second : (slotRegion initial i).Contains (slotAddress initial i + 1#64) := by
    simpa using offset_in_region (slot_valid entry fi) (i := 1) (by decide : 1 < 96)
  have neq0 : addr ≠ slotAddress initial i := fun eq => away (eq ▸ first)
  have neq1 : addr ≠ slotAddress initial i + 1#64 := fun eq => away (eq ▸ second)
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have keySlice := slot_slice entry (i := i) (off := 8) (n := (keyLoan initial).size) fi (by decide) (by omega)
  have valueSlice := slot_slice entry (i := i) (off := 24) (n := (valueLoan initial).size) fi (by decide) (by omega)
  have keyAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains addr :=
    fun hit => away (keySlice.2 addr hit)
  have valueAway : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains addr :=
    fun hit => away (valueSlice.2 addr hit)
  have mem := effect.outside addr (.inl readable) neq0 neq1 keyAway valueAway
  exact congrArg (fun v : Option (BitVec 8) => UInt8.ofBitVec (v.getD 0)) mem

theorem installed_padding {p : Placement} {initial before after : Machine} {base : Address} {i off : Nat}
    (entry : Entry p initial base) (effect : Installed p initial before after i)
    (fit : i < 16) (bound : off < 96) (first : off ≠ 0) (second : off ≠ 1)
    (notKey : ¬(8 ≤ off ∧ off < 8 + (keyLoan initial).size))
    (notValue : ¬(24 ≤ off ∧ off < 24 + (valueLoan initial).size)) :
    slotByte p initial after i off = slotByte p initial before i off := by
  let addr := slotAddress initial i + BitVec.ofNat 64 off
  have own : (slotRegion initial i).Contains addr := offset_in_region (slot_valid entry fit) bound
  have readable : Readable initial addr := slot_readable entry fit own
  have neq0 : addr ≠ slotAddress initial i := by
    simpa [addr] using slot_offsets_different entry (i := i) (x := off) (y := 0) fit bound (by decide) first
  have neq1 : addr ≠ slotAddress initial i + 1#64 := by
    simpa [addr] using slot_offsets_different entry (i := i) (x := off) (y := 1) fit bound (by decide) second
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have keyAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains addr := by
    intro hit
    exact notKey ((slice_contains_offset (i := i) (start := 8) (n := (keyLoan initial).size) (off := off)
      entry fit (by decide) (by omega) bound).mp hit)
  have valueAway : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains addr := by
    intro hit
    exact notValue ((slice_contains_offset (i := i) (start := 24) (n := (valueLoan initial).size) (off := off)
      entry fit (by decide) (by omega) bound).mp hit)
  have mem := effect.outside addr (.inl readable) neq0 neq1 keyAway valueAway
  exact congrArg (fun v : Option (BitVec 8) => UInt8.ofBitVec (v.getD 0)) mem

theorem installed_byte {p : Placement} {initial before after : Machine} {base : Address} {i off : Nat}
    (entry : Entry p initial base) (effect : Installed p initial before after i)
    (fit : i < 16) (bound : off < 96)
    (loans : ∀ a, (keyLoan initial).Contains a ∨ (valueLoan initial).Contains a →
      (view p before).byteAt a = (view p initial).byteAt a) :
    slotByte p initial after i off = overwriteByte (input p initial) (slotByte p initial before i) off := by
  have keyLen : (input p initial).key.length = (keyLoan initial).size := by simp [input,bytes]
  have valueLen : (input p initial).value.length = (valueLoan initial).size := by simp [input,bytes]
  unfold overwriteByte
  by_cases zero : off = 0
  · subst off
    simp [slotByte,effect.keySize,keyLen,UInt8.ofNat]
  · rw [if_neg zero]
    by_cases one : off = 1
    · subst off
      simp [slotByte,effect.valueSize,valueLen,UInt8.ofNat]
    · rw [if_neg one]
      by_cases key : keyOffset ≤ off ∧ off < keyOffset + (input p initial).key.length
      · rw [if_pos key]
        have fitKey : off - 8 < (keyLoan initial).size := by
          have h : off < 8 + (keyLoan initial).size := by simpa [keyOffset,keyLen] using key.2
          omega
        have addr : slotAddress initial i + BitVec.ofNat 64 off =
            slotAddress initial i + 8#64 + BitVec.ofNat 64 (off-8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by simpa [keyOffset] using key.1)]
        have own : (keyLoan initial).Contains ((keyLoan initial).base + BitVec.ofNat 64 (off-8)) :=
          offset_in_region (entry.readValid _ (by simp [readRegions])) fitKey
        unfold slotByte
        rw [addr,effect.key (off-8) fitKey,loans _ (.inl own)]
        simp [input,bytes,keyOffset,fitKey]
      · rw [if_neg key]
        by_cases value : valueOffset ≤ off ∧ off < valueOffset + (input p initial).value.length
        · rw [if_pos value]
          have fitValue : off - 24 < (valueLoan initial).size := by
            have h : off < 24 + (valueLoan initial).size := by simpa [valueOffset,valueLen] using value.2
            omega
          have addr : slotAddress initial i + BitVec.ofNat 64 off =
              slotAddress initial i + 24#64 + BitVec.ofNat 64 (off-24) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by simpa [valueOffset] using value.1)]
          have own : (valueLoan initial).Contains ((valueLoan initial).base + BitVec.ofNat 64 (off-24)) :=
            offset_in_region (entry.readValid _ (by simp [readRegions])) fitValue
          unfold slotByte
          rw [addr,effect.value (off-24) fitValue,loans _ (.inr own)]
          simp [input,bytes,valueOffset,fitValue]
        · rw [if_neg value]
          exact installed_padding entry effect fit bound zero one (by simpa [keyOffset,keyLen] using key)
            (by simpa [valueOffset,valueLen] using value)

theorem count_region_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (⟨countAddress s,8⟩ : Region).Valid := by
  have valid := table_valid entry
  change (countAddress s).toNat + (8+capacity*slotSize) ≤ 2^64 at valid
  change (countAddress s).toNat + 8 ≤ 2^64
  omega

theorem count_slot_disjoint {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) : (⟨countAddress s,8⟩ : Region).Disjoint (slotRegion s i) := by
  intro a countHit slotHit
  have stateValid := entry.stateValid
  simp only [entriesOffset,capacity,slotSize] at stateValid
  have countNat : (countAddress s).toNat = (stateAddress s).toNat+496 := by
    simp only [countAddress,countOffset,BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [show 496 % 2^64 = 496 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat+8 at countHit
  change (slotAddress s i).toNat ≤ a.toNat ∧ a.toNat < (slotAddress s i).toNat+96 at slotHit
  rw [countNat] at countHit
  rw [slot_nat entry fit] at slotHit
  omega

theorem count_patch_outside {p : Placement} {initial s : Machine} {base a : Address}
    (entry : Entry p initial base) (value : Address) (away : ¬(⟨countAddress initial,8⟩ : Region).Contains a)
    (allowed : Readable initial a ∨ Writable initial a) :
    (patchWord s (p.physical (countAddress initial)) value).mem[(p.physical a).toNat]? = s.mem[(p.physical a).toNat]? := by
  have width (j : Nat) (fit : j < 8) : Writable initial (countAddress initial + BitVec.ofNat 64 j) :=
    ⟨table initial,by simp [writeRegions],count_inside entry j fit⟩
  apply patch_word_outside
  intro j fit same
  rw [← entry.platform.contiguous _ width (count_aligned entry) j fit] at same
  have distinct : countAddress initial + BitVec.ofNat 64 j ≠ a :=
    fun hit => away (hit ▸ offset_in_region (count_region_valid entry) fit)
  exact entry.platform.backingSeparate _ _ distinct (width j fit) allowed same.symm

theorem count_patch_value {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (value : Address) :
    mappedBytes (view p (patchWord s (p.physical (countAddress initial)) value)) (countAddress initial) 8 = value := by
  have width (j : Nat) (fit : j < 8) : Writable initial (countAddress initial + BitVec.ofNat 64 j) :=
    ⟨table initial,by simp [writeRegions],count_inside entry j fit⟩
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p (patchWord s (p.physical (countAddress initial)) value))
      (countAddress initial) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside,decide_true,Bool.true_and,bitSplit] at octet
  rw [octet]
  change (((patchWord s (p.physical (countAddress initial)) value).mem[
    (p.physical (countAddress initial + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [entry.platform.contiguous _ width (count_aligned entry) _ byteFits,patch_word_byte _ _ _ _ byteFits]
  simp [BitVec.getLsbD_ushiftRight,inside,bitSplit]

theorem reserve_from_exit {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i false s) (space : count p initial < capacity) (within : i ≤ count p initial) :
    ∃ trace shifted ready, Replay base (Discv5.LogDistance.RISCV64.link initial) s trace ready ∧
      UpdateRegisters p initial base i ready ∧ Shifted p initial s shifted i (count p initial) ∧
      ready.mem = (patchWord shifted (p.physical (countAddress initial))
        (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)).mem := by
  have route : ∃ trace shifted, Replay base (Discv5.LogDistance.RISCV64.link initial) s trace shifted ∧
      ShiftEnd p initial base i shifted ∧ Shifted p initial s shifted i (count p initial) := by
    by_cases last : i = count p initial
    · obtain ⟨trace,t,run,at58,mem⟩ := append_from_exit entry exit space last
      refine ⟨trace,t,run,at58,⟨?_,?_⟩⟩
      · intro k fits byte byteFit
        rw [if_neg (by omega : ¬(i < k ∧ k ≤ count p initial))]
        apply shiftedByte_mem
        rw [mem]
      · intro a _ _
        rw [mem]
    · obtain ⟨trace,t,run,at58,shifted⟩ := shift_from_exit entry checked exit space (by omega)
      exact ⟨trace,t,run,at58,shifted⟩
  obtain ⟨head,shifted,run,at58,shiftedEffect⟩ := route
  obtain ⟨tail,ready,commit,update,mem,_⟩ := count_ready entry at58
  exact ⟨_,shifted,ready,run.append commit,update,shiftedEffect,mem⟩

theorem reserve_slot_bytes {p : Placement} {initial s shifted ready : Machine} {base : Address} {i k off : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base i false s)
    (shift : Shifted p initial s shifted i (count p initial))
    (mem : ready.mem = (patchWord shifted (p.physical (countAddress initial))
      (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)).mem)
    (fit : k < 16) (bound : off < 96) :
    slotByte p initial ready k off =
      slotByte p initial initial (if i < k ∧ k ≤ count p initial then k-1 else k) off := by
  let addr := slotAddress initial k + BitVec.ofNat 64 off
  have own : (slotRegion initial k).Contains addr := offset_in_region (slot_valid entry fit) bound
  have readable : Readable initial addr := slot_readable entry fit own
  have away : ¬(⟨countAddress initial,8⟩ : Region).Contains addr :=
    fun hit => count_slot_disjoint entry fit addr hit own
  have patch : ready.mem[(p.physical addr).toNat]? = shifted.mem[(p.physical addr).toNat]? := by
    rw [mem]
    exact count_patch_outside entry _ away (.inl readable)
  have same : shiftedByte p initial ready k off = shiftedByte p initial shifted k off := shiftedByte_mem patch
  let source := if i < k ∧ k ≤ count p initial then k-1 else k
  have sourceFit : source < 16 := by dsimp [source]; split <;> omega
  have sourceOwn : (slotRegion initial source).Contains (slotAddress initial source + BitVec.ofNat 64 off) :=
    offset_in_region (slot_valid entry sourceFit) bound
  have sourceReadable : Readable initial (slotAddress initial source + BitVec.ofNat 64 off) :=
    slot_readable entry sourceFit sourceOwn
  have sourceAway : ¬(stack initial).Contains (slotAddress initial source + BitVec.ofNat 64 off) := by
    intro hit
    exact entry.stackApart (table initial) (by simp) _ hit (slot_in_table entry sourceFit _ sourceOwn)
  have sourceSame := exit.unchanged _ sourceReadable sourceAway
  change UInt8.ofBitVec (shiftedByte p initial ready k off) = _
  rw [same,shift.slots k fit off bound]
  change UInt8.ofBitVec ((view p s).byteAt (slotAddress initial source + BitVec.ofNat 64 off)) =
    UInt8.ofBitVec ((view p initial).byteAt (slotAddress initial source + BitVec.ofNat 64 off))
  exact congrArg UInt8.ofBitVec sourceSame

theorem reserve_loans {p : Placement} {initial s shifted ready : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base i false s)
    (space : count p initial < capacity) (shift : Shifted p initial s shifted i (count p initial))
    (mem : ready.mem = (patchWord shifted (p.physical (countAddress initial))
      (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)).mem) :
    ∀ a, (keyLoan initial).Contains a ∨ (valueLoan initial).Contains a →
      (view p ready).byteAt a = (view p initial).byteAt a := by
  intro a loan
  have readable : Readable initial a := by
    rcases loan with key | value
    · exact ⟨keyLoan initial,by simp [readRegions],key⟩
    · exact ⟨valueLoan initial,by simp [readRegions],value⟩
  have awayTable : ¬(table initial).Contains a := by
    intro hit
    rcases loan with key | value
    · exact entry.tableApart (keyLoan initial) (by simp) a hit key
    · exact entry.tableApart (valueLoan initial) (by simp) a hit value
  have awayStack : ¬(stack initial).Contains a := by
    intro hit
    rcases loan with key | value
    · exact entry.stackApart (keyLoan initial) (by simp) a hit key
    · exact entry.stackApart (valueLoan initial) (by simp) a hit value
  have awayCount : ¬(⟨countAddress initial,8⟩ : Region).Contains a := by
    intro hit
    apply awayTable
    change (countAddress initial).toNat ≤ a.toNat ∧ a.toNat < (countAddress initial).toNat+8 at hit
    change (countAddress initial).toNat ≤ a.toNat ∧ a.toNat < (countAddress initial).toNat+(8+capacity*slotSize)
    omega
  have awaySlots : ∀ k, i < k → k ≤ count p initial → ¬(slotRegion initial k).Contains a := by
    intro k left right hit
    have fit : k < 16 := by simp [capacity] at space; omega
    exact awayTable (slot_in_table entry fit a hit)
  change (ready.mem[(p.physical a).toNat]?).getD 0 = (view p initial).byteAt a
  rw [mem,count_patch_outside entry _ awayCount (.inl readable),shift.outside a awaySlots (.inl readable)]
  exact exit.unchanged a readable awayStack

theorem reserve_count {p : Placement} {initial shifted ready : Machine} {base : Address}
    (entry : Entry p initial base)
    (mem : ready.mem = (patchWord shifted (p.physical (countAddress initial))
      (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)).mem) :
    mappedBytes (view p ready) (countAddress initial) 8 =
      mappedBytes (view p initial) (countAddress initial) 8 + 1#64 := by
  have same : view p ready = view p (patchWord shifted (p.physical (countAddress initial))
      (mappedBytes (view p initial) (countAddress initial) 8 + 1#64)) := by
    simp [view,mem]
  rw [same]
  exact count_patch_value entry _

private theorem mappedBytes_congr {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest,first]

theorem Installed.count_unchanged {p : Placement} {initial before after : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (effect : Installed p initial before after i) (fit : i < 16) :
    mappedBytes (view p after) (countAddress initial) 8 = mappedBytes (view p before) (countAddress initial) 8 := by
  apply mappedBytes_congr
  intro k bound
  let a := countAddress initial + BitVec.ofNat 64 k
  have countOwn : (⟨countAddress initial,8⟩ : Region).Contains a := offset_in_region (count_region_valid entry) bound
  have away : ¬(slotRegion initial i).Contains a := fun hit => count_slot_disjoint entry fit a countOwn hit
  have readable : Readable initial a := ⟨table initial,by simp [readRegions],count_inside entry k bound⟩
  have first : (slotRegion initial i).Contains (slotAddress initial i) := by
    simpa using offset_in_region (slot_valid entry fit) (i := 0) (by decide : 0 < 96)
  have second : (slotRegion initial i).Contains (slotAddress initial i + 1#64) := by
    simpa using offset_in_region (slot_valid entry fit) (i := 1) (by decide : 1 < 96)
  have keyBound : (keyLoan initial).size ≤ 16 := by simpa [keyCapacity] using entry.keySize.2
  have valueBound : (valueLoan initial).size ≤ 64 := by simpa [valueCapacity] using entry.valueSize
  have keySlice := slot_slice entry (i := i) (off := 8) (n := (keyLoan initial).size) fit (by decide) (by omega)
  have valueSlice := slot_slice entry (i := i) (off := 24) (n := (valueLoan initial).size) fit (by decide) (by omega)
  have ne0 : a ≠ slotAddress initial i := fun eq => away (eq ▸ first)
  have ne1 : a ≠ slotAddress initial i + 1#64 := fun eq => away (eq ▸ second)
  have keyAway : ¬(⟨slotAddress initial i + 8#64,(keyLoan initial).size⟩ : Region).Contains a :=
    fun hit => away (keySlice.2 a hit)
  have valueAway : ¬(⟨slotAddress initial i + 24#64,(valueLoan initial).size⟩ : Region).Contains a :=
    fun hit => away (valueSlice.2 a hit)
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (effect.outside a (.inl readable) ne0 ne1 keyAway valueAway)

theorem exit_loans {p : Placement} {initial s : Machine} {base : Address} {i : Nat} {same : Bool}
    (entry : Entry p initial base) (exit : ScanExit p initial base i same s) :
    ∀ a, (keyLoan initial).Contains a ∨ (valueLoan initial).Contains a →
      (view p s).byteAt a = (view p initial).byteAt a := by
  intro a loan
  have readable : Readable initial a := by
    rcases loan with key | value
    · exact ⟨keyLoan initial,by simp [readRegions],key⟩
    · exact ⟨valueLoan initial,by simp [readRegions],value⟩
  have away : ¬(stack initial).Contains a := by
    intro hit
    rcases loan with key | value
    · exact entry.stackApart (keyLoan initial) (by simp) a hit key
    · exact entry.stackApart (valueLoan initial) (by simp) a hit value
  exact exit.unchanged a readable away

theorem exit_slot_byte {p : Placement} {initial s : Machine} {base : Address} {i k off : Nat} {same : Bool}
    (entry : Entry p initial base) (exit : ScanExit p initial base i same s)
    (fit : k < 16) (bound : off < 96) : slotByte p initial s k off = slotByte p initial initial k off := by
  have own : (slotRegion initial k).Contains (slotAddress initial k + BitVec.ofNat 64 off) :=
    offset_in_region (slot_valid entry fit) bound
  have readable := slot_readable entry fit own
  have away : ¬(stack initial).Contains (slotAddress initial k + BitVec.ofNat 64 off) := by
    intro hit
    exact entry.stackApart (table initial) (by simp) _ hit (slot_in_table entry fit _ own)
  exact congrArg UInt8.ofBitVec (exit.unchanged _ readable away)

theorem exit_count {p : Placement} {initial s : Machine} {base : Address} {i : Nat} {same : Bool}
    (entry : Entry p initial base) (exit : ScanExit p initial base i same s) :
    mappedBytes (view p s) (countAddress initial) 8 = mappedBytes (view p initial) (countAddress initial) 8 := by
  apply mappedBytes_congr
  intro k fit
  have own : (table initial).Contains (countAddress initial + BitVec.ofNat 64 k) := count_inside entry k fit
  have readable : Readable initial (countAddress initial + BitVec.ofNat 64 k) := ⟨table initial,by simp [readRegions],own⟩
  have away : ¬(stack initial).Contains (countAddress initial + BitVec.ofNat 64 k) := by
    intro hit
    exact entry.stackApart (table initial) (by simp) _ hit own
  exact exit.unchanged _ readable away

theorem replacement_result {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i true s) (fit : i < 16) :
    ∃ trace t, Replay base (Discv5.LogDistance.RISCV64.link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (Discv5.LogDistance.RISCV64.link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ j < 13, Discv5.Bucket.RISCV64.savedGpr t j = Discv5.Bucket.RISCV64.savedGpr initial j) ∧
      mappedBytes (view p t) (countAddress initial) 8 = mappedBytes (view p initial) (countAddress initial) 8 ∧
      readSlot p initial t i = input p initial ∧
      (∀ k < 16, ∀ off < 96, slotByte p initial t k off =
        outputByte (.replaced i) (input p initial) (slotByte p initial initial) (count p initial) k off) := by
  obtain ⟨trace,t,run,frame,pc,status,sp,saved,effect,length⟩ := update_installed entry checked (replacement_ready exit) fit
  have loans := exit_loans entry exit
  refine ⟨trace,t,run,frame,pc,status,sp,saved,(effect.count_unchanged entry fit).trans (exit_count entry exit),
    installed_reference_entry entry effect loans,?_⟩
  intro k bound off byteFit
  by_cases same : k = i
  · subst k
    simp only [outputByte,if_true]
    rw [installed_byte entry effect fit byteFit loans]
    unfold overwriteByte
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    exact exit_slot_byte entry exit fit byteFit
  · simp only [outputByte,if_neg same]
    exact (installed_other_slots entry effect fit bound (Ne.symm same) byteFit).trans
      (exit_slot_byte entry exit bound byteFit)

theorem insertion_result {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (exit : ScanExit p initial base i false s) (space : count p initial < capacity) (within : i ≤ count p initial) :
    ∃ trace t, Replay base (Discv5.LogDistance.RISCV64.link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (Discv5.LogDistance.RISCV64.link initial) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ j < 13, Discv5.Bucket.RISCV64.savedGpr t j = Discv5.Bucket.RISCV64.savedGpr initial j) ∧
      mappedBytes (view p t) (countAddress initial) 8 = mappedBytes (view p initial) (countAddress initial) 8 + 1#64 ∧
      readSlot p initial t i = input p initial ∧
      (∀ k < 16, ∀ off < 96, slotByte p initial t k off =
        outputByte (.inserted i) (input p initial) (slotByte p initial initial) (count p initial) k off) := by
  have fit : i < 16 := by simp [capacity] at space; omega
  obtain ⟨head,shifted,ready,reserve,update,shiftedEffect,mem⟩ :=
    reserve_from_exit entry checked exit space within
  obtain ⟨tail,t,run,frame,pc,status,sp,saved,effect,length⟩ := update_installed entry checked update fit
  have loans := reserve_loans entry exit space shiftedEffect mem
  refine ⟨_,t,reserve.append run,frame,pc,status,sp,saved,
    (effect.count_unchanged entry fit).trans (reserve_count entry mem),installed_reference_entry entry effect loans,?_⟩
  intro k bound off byteFit
  by_cases same : k = i
  · subst k
    simp only [outputByte,if_true]
    rw [installed_byte entry effect fit byteFit loans]
    unfold overwriteByte
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    simpa using reserve_slot_bytes entry exit shiftedEffect mem fit byteFit
  · simp only [outputByte,if_neg same]
    have shifted := reserve_slot_bytes entry exit shiftedEffect mem bound byteFit
    have installed := installed_other_slots entry effect fit bound (Ne.symm same) byteFit
    by_cases moving : i < k ∧ k ≤ count p initial <;> simp [moving] at shifted ⊢
    all_goals exact installed.trans shifted

def chosen (p : Placement) (s : Machine) : Nat := insertionIndex (oldEntries p s) (input p s).key
def matched (p : Placement) (s : Machine) : Bool := (scan (input p s).key (oldEntries p s)).2

theorem outcome_native (p : Placement) (s : Machine) :
    decideUpdate (oldEntries p s) (input p s).key =
      (if matched p s then Outcome.replaced (chosen p s)
       else if count p s < capacity then Outcome.inserted (chosen p s) else Outcome.full) := by
  have same := scan_same (input p s).key (oldEntries p s)
  rw [scan_index] at same
  change (matched p s = true ↔ ((oldEntries p s)[chosen p s]?).map Discv5.EntrySet.Entry.key = some (input p s).key) at same
  unfold decideUpdate
  change (match (oldEntries p s)[chosen p s]? with
    | some old => if old.key = (input p s).key then Outcome.replaced (chosen p s)
        else if (oldEntries p s).length < capacity then Outcome.inserted (chosen p s) else Outcome.full
    | none => if (oldEntries p s).length < capacity then Outcome.inserted (chosen p s) else Outcome.full) = _
  rw [show (oldEntries p s).length = count p s by simp [oldEntries,entries]]
  split
  · rename_i old available
    rw [available] at same
    by_cases equality : old.key = (input p s).key
    · have yes := same.mpr (congrArg some equality)
      rw [if_pos equality,if_pos yes]
    · have no : matched p s ≠ true := fun hit => equality (Option.some.inj (same.mp hit))
      rw [if_neg equality,if_neg no]
  · rename_i absent
    rw [absent] at same
    have no : matched p s ≠ true := fun hit => by cases same.mp hit
    rw [if_neg no]

def ByteResult (p : Placement) (s t : Machine) : Prop :=
  let outcome := decideUpdate (oldEntries p s) (input p s).key
  t.regs.get? .x10 = some (returnCode outcome) ∧
  mappedBytes (view p t) (countAddress s) 8 =
    mappedBytes (view p s) (countAddress s) 8 + (match outcome with | .inserted _ => 1#64 | _ => 0#64) ∧
  ∀ k < 16, ∀ off < 96, slotByte p s t k off =
    outputByte outcome (input p s) (slotByte p s s) (count p s) k off

theorem byte_result_from_entry {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ trace t, Completed base s t trace ∧ Frame p s t ∧ ByteResult p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ j < 13, Discv5.Bucket.RISCV64.savedGpr t j = Discv5.Bucket.RISCV64.savedGpr s j) := by
  obtain ⟨head,u,scanRun,exit⟩ := scan_from_entry entry
  have bound : chosen p s ≤ count p s := chosen_bound p s
  have outcome := outcome_native p s
  by_cases same : matched p s = true
  · have same' : (scan (input p s).key (oldEntries p s)).2 = true := same
    rw [same'] at exit
    have atExit : ScanExit p s base (chosen p s) true u := exit
    have fit : chosen p s < 16 := by
      have h := chosen_found (p := p) (s := s) same
      change chosen p s < count p s at h
      have limit := entry.countBound
      simp [capacity] at limit
      omega
    obtain ⟨tail,t,run,frame,pc,status,sp,saved,countEq,_,bytes⟩ := replacement_result entry checked atExit fit
    have choice : decideUpdate (oldEntries p s) (input p s).key = .replaced (chosen p s) := by simpa [same] using outcome
    refine ⟨_,t,⟨scanRun.append run,pc⟩,frame,?_,sp,saved⟩
    simp only [ByteResult,choice,returnCode,BitVec.add_zero]
    exact ⟨status,countEq,bytes⟩
  · have missing : matched p s = false := by cases h : matched p s <;> simp_all
    have missing' : (scan (input p s).key (oldEntries p s)).2 = false := missing
    rw [missing'] at exit
    have atExit : ScanExit p s base (chosen p s) false u := exit
    by_cases room : count p s < capacity
    · obtain ⟨tail,t,run,frame,pc,status,sp,saved,countEq,_,bytes⟩ := insertion_result entry checked atExit room bound
      have choice : decideUpdate (oldEntries p s) (input p s).key = .inserted (chosen p s) := by simpa [missing,room] using outcome
      refine ⟨_,t,⟨scanRun.append run,pc⟩,frame,?_,sp,saved⟩
      simp only [ByteResult,choice,returnCode]
      exact ⟨status,countEq,bytes⟩
    · have full : count p s = capacity := by have h := entry.countBound; omega
      obtain ⟨tail,t,run,frame,pc,status,sp,saved,unchanged⟩ := full_path entry atExit full
      have choice : decideUpdate (oldEntries p s) (input p s).key = .full := by simpa [missing,room] using outcome
      have countEq : mappedBytes (view p t) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 := by
        apply mappedBytes_congr
        intro j fit
        exact unchanged _ (count_inside entry j fit)
      have bytes : ∀ k < 16, ∀ off < 96, slotByte p s t k off = slotByte p s s k off := by
        intro k fit off byteFit
        have own : (slotRegion s k).Contains (slotAddress s k + BitVec.ofNat 64 off) :=
          offset_in_region (slot_valid entry fit) byteFit
        exact congrArg UInt8.ofBitVec (unchanged _ (slot_in_table entry fit _ own))
      refine ⟨_,t,⟨scanRun.append run,pc⟩,frame,?_,sp,saved⟩
      simp only [ByteResult,choice,returnCode,BitVec.add_zero,outputByte]
      exact ⟨status,countEq,bytes⟩

theorem NativeRun.completed_unique {stop : Address} {s t u : Machine} {n m : Nat}
    (left : NativeRun stop s n t) (right : NativeRun stop s m u)
    (leftDone : t.regs.get? .PC = some stop) (rightDone : u.regs.get? .PC = some stop) : t = u := by
  obtain ⟨k,rest,_⟩ := left.extension right leftDone
  cases rest with
  | done => rfl
  | next running _ _ => exact (running rightDone).elim

theorem byte_result_universal {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (done : Completed base s t trace) : ByteResult p s t ∧ Frame p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ j < 13, Discv5.Bucket.RISCV64.savedGpr t j = Discv5.Bucket.RISCV64.savedGpr s j) := by
  obtain ⟨witness,u,witnessDone,frame,result,sp,saved⟩ := byte_result_from_entry entry checked
  have equal := (completed_native entry witnessDone).completed_unique (completed_native entry done) witnessDone.2 done.2
  subst t
  exact ⟨result,frame,sp,saved⟩

theorem readSlot_of_bytes {p : Placement} {initial after : Machine} {base : Address} {i j : Nat}
    (entry : Entry p initial base) (used : j < count p initial)
    (same : ∀ off < 96, slotByte p initial after i off = slotByte p initial initial j off) :
    readSlot p initial after i = readSlot p initial initial j := by
  have member : readSlot p initial initial j ∈ oldEntries p initial := by
    simp only [oldEntries,entries,List.mem_map,List.mem_range]
    exact ⟨j,used,rfl⟩
  have valid := entry.slotsValid _ member
  have keyBound : (slotByte p initial initial j 0).toNat ≤ 16 := by
    simpa [Discv5.EntrySet.Entry.Valid,readSlot,bytes,keyCapacity] using valid.2.1
  have valueBound : (slotByte p initial initial j 1).toNat ≤ 64 := by
    simpa [Discv5.EntrySet.Entry.Valid,readSlot,bytes,valueCapacity] using valid.2.2
  have tag0 := same 0 (by decide)
  have tag1 := same 1 (by decide)
  unfold readSlot
  rw [tag0,tag1]
  congr 1
  · unfold bytes
    apply List.map_congr_left
    intro k member
    have fit : k < (slotByte p initial initial j 0).toNat := List.mem_range.mp member
    have byte := same (8+k) (by omega)
    simpa [slotByte,keyOffset,BitVec.add_assoc,← BitVec.ofNat_add] using byte
  · unfold bytes
    apply List.map_congr_left
    intro k member
    have fit : k < (slotByte p initial initial j 1).toNat := List.mem_range.mp member
    have byte := same (24+k) (by omega)
    simpa [slotByte,valueOffset,BitVec.add_assoc,← BitVec.ofNat_add] using byte

theorem slot_read_at (p : Placement) (initial current : Machine) (slot start size : Nat) {i : Nat} (fit : i < size) :
    (bytes p current (slotAddress initial slot + BitVec.ofNat 64 start) size)[i]'(by simp [bytes]; exact fit) =
      slotByte p initial current slot (start + i) := by
  simp [bytes,slotByte,fit,BitVec.add_assoc,← BitVec.ofNat_add]

theorem input_valid {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) :
    (input p initial).Valid := by
  obtain ⟨nonzero,keyFits⟩ := entry.keySize
  have valueFits := entry.valueSize
  unfold Discv5.EntrySet.Entry.Valid input
  simp only [bytes,List.length_map,List.length_range]
  exact ⟨nonzero,keyFits,valueFits⟩

theorem slot_matches {p : Placement} {initial current : Machine} {i : Nat} {wanted : Discv5.EntrySet.Entry}
    (valid : wanted.Valid)
    (keyTag : slotByte p initial current i 0 = UInt8.ofNat wanted.key.length)
    (valTag : slotByte p initial current i 1 = UInt8.ofNat wanted.value.length)
    (keys : ∀ j (fits : j < wanted.key.length), slotByte p initial current i (keyOffset+j) = wanted.key[j])
    (values : ∀ j (fits : j < wanted.value.length), slotByte p initial current i (valueOffset+j) = wanted.value[j]) :
    readSlot p initial current i = wanted := by
  obtain ⟨_,keyFits,valFits⟩ := valid
  have kk : wanted.key.length < 256 := by change wanted.key.length ≤ 16 at keyFits; omega
  have vv : wanted.value.length < 256 := by change wanted.value.length ≤ 64 at valFits; omega
  have kLen : (slotByte p initial current i 0).toNat = wanted.key.length := by
    rw [keyTag]
    change wanted.key.length % 256 = wanted.key.length
    exact Nat.mod_eq_of_lt kk
  have vLen : (slotByte p initial current i 1).toNat = wanted.value.length := by
    rw [valTag]
    change wanted.value.length % 256 = wanted.value.length
    exact Nat.mod_eq_of_lt vv
  unfold readSlot
  rw [kLen,vLen]
  congr 1
  · apply List.ext_getElem (by simp [bytes])
    intro j _ hj
    rw [slot_read_at _ _ _ _ _ _ hj]
    exact keys j hj
  · apply List.ext_getElem (by simp [bytes])
    intro j _ hj
    rw [slot_read_at _ _ _ _ _ _ hj]
    exact values j hj

theorem slot_overwritten {p : Placement} {initial current : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base)
    (same : ∀ off < 96, slotByte p initial current i off = overwriteByte (input p initial) (slotByte p initial initial i) off) :
    readSlot p initial current i = input p initial := by
  have valid := input_valid entry
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply slot_matches valid
  · rw [same 0 (by decide)]
    simp [overwriteByte]
  · rw [same 1 (by decide)]
    simp [overwriteByte]
  · intro k hk
    have fits : keyOffset+k < 96 := by change 8+k < 96; change (input p initial).key.length ≤ 16 at keyFit; omega
    rw [same _ fits]
    have key : keyOffset ≤ keyOffset+k ∧ keyOffset+k < keyOffset + (input p initial).key.length := by omega
    have lower : keyOffset+k ≠ 0 := by change 8+k ≠ 0; omega
    have lower' : keyOffset+k ≠ 1 := by change 8+k ≠ 1; omega
    simp only [overwriteByte,if_neg lower,if_neg lower',if_pos key,Nat.add_sub_cancel_left]
    exact getElem!_pos (input p initial).key k hk
  · intro k hk
    have fits : valueOffset+k < 96 := by change 24+k < 96; change (input p initial).value.length ≤ 64 at valFit; omega
    rw [same _ fits]
    have value : valueOffset ≤ valueOffset+k ∧ valueOffset+k < valueOffset + (input p initial).value.length := by omega
    have key : ¬(keyOffset ≤ valueOffset+k ∧ valueOffset+k < keyOffset + (input p initial).key.length) := by
      change ¬(8 ≤ 24+k ∧ 24+k < 8+(input p initial).key.length)
      change (input p initial).key.length ≤ 16 at keyFit
      omega
    have lower : valueOffset+k ≠ 0 := by change 24+k ≠ 0; omega
    have lower' : valueOffset+k ≠ 1 := by change 24+k ≠ 1; omega
    simp only [overwriteByte,if_neg lower,if_neg lower',if_neg key,if_pos value,Nat.add_sub_cancel_left]
    exact getElem!_pos (input p initial).value k hk

theorem entries_count (p : Placement) (initial current : Machine) (n : Nat) :
    (entries p initial current n).length = n := by simp [entries]

theorem entries_at (p : Placement) (initial current : Machine) (n i : Nat) (fit : i < n) :
    (entries p initial current n)[i]'(by simpa [entries] using fit) = readSlot p initial current i := by
  simp [entries,fit]

private theorem old_entry_at (p : Placement) (s : Machine) (i : Nat) (fit : i < (oldEntries p s).length) :
    (oldEntries p s)[i] = readSlot p s s i := by
  simpa [oldEntries] using entries_at p s s (count p s) i (by simpa [oldEntries,entries] using fit)

private theorem inserted_entry (p : Placement) (s : Machine) {index i : Nat} (bound : index ≤ count p s)
    (fits : i < ((oldEntries p s).take index ++ input p s :: (oldEntries p s).drop index).length) :
    ((oldEntries p s).take index ++ input p s :: (oldEntries p s).drop index)[i] =
      if i < index then readSlot p s s i else if i = index then input p s else readSlot p s s (i-1) := by
  have front : ((oldEntries p s).take index).length = index := by
    rw [List.length_take,show (oldEntries p s).length = count p s by simp [oldEntries,entries],Nat.min_eq_left bound]
  by_cases earlier : i < index
  · have valid : i < ((oldEntries p s).take index).length := by rwa [front]
    rw [List.getElem_append_left valid,List.getElem_take,old_entry_at,if_pos earlier]
  · have later : ((oldEntries p s).take index).length ≤ i := by rw [front]; omega
    rw [List.getElem_append_right later,if_neg earlier]
    by_cases same : i = index
    · have first : i - ((oldEntries p s).take index).length = 0 := by rw [front,same]; omega
      simp only [first,List.getElem_cons_zero,if_pos same]
    · have offset : i - ((oldEntries p s).take index).length = (i - index - 1) + 1 := by rw [front]; omega
      have source : index + (i - index - 1) = i - 1 := by omega
      simp only [offset,List.getElem_cons_succ,List.getElem_drop,source,old_entry_at,if_neg same]

theorem logical_entries {p : Placement} {initial t : Machine} {base : Address}
    (entry : Entry p initial base) (result : ByteResult p initial t) :
    entries p initial t (update (oldEntries p initial) (input p initial)).2.length =
      (update (oldEntries p initial) (input p initial)).2 := by
  have orig : (oldEntries p initial).length = count p initial := by simp [oldEntries,entries]
  have bound : chosen p initial ≤ count p initial := chosen_bound p initial
  let outcome := decideUpdate (oldEntries p initial) (input p initial).key
  have byte := result.2.2
  change ∀ k < 16, ∀ off < 96, slotByte p initial t k off =
    outputByte outcome (input p initial) (slotByte p initial initial) (count p initial) k off at byte
  unfold outcome at byte
  unfold update
  rw [outcome_native] at byte ⊢
  by_cases matched : matched p initial = true
  · rw [if_pos matched] at byte ⊢
    simp only
    apply List.ext_getElem (entries_count _ _ _ _)
    intro i _ hi
    have old : i < count p initial := by rwa [List.length_set,orig] at hi
    have fit : i < 16 := by have h := entry.countBound; simp [capacity] at h; omega
    rw [entries_at _ _ _ _ _ hi]
    by_cases same : i = chosen p initial
    · subst i
      rw [List.getElem_set_self hi]
      apply slot_overwritten entry
      intro k hk
      simpa only [outputByte,if_pos rfl] using byte _ fit _ hk
    · rw [List.getElem_set_ne (Ne.symm same),old_entry_at]
      apply readSlot_of_bytes entry old
      intro k hk
      simpa only [outputByte,if_neg same] using byte _ fit _ hk
  · rw [if_neg matched] at byte ⊢
    by_cases room : count p initial < capacity
    · rw [if_pos room] at byte ⊢
      simp only
      apply List.ext_getElem (entries_count _ _ _ _)
      intro i _ hi
      have range : i < count p initial+1 := by
        simpa only [List.length_append,List.length_take,List.length_cons,List.length_drop,orig,
          Nat.min_eq_left bound,show chosen p initial + (count p initial - chosen p initial + 1) = count p initial+1 by omega] using hi
      have fit : i < 16 := by simp [capacity] at room; omega
      rw [entries_at _ _ _ _ _ hi,inserted_entry p initial (index := chosen p initial) bound hi]
      by_cases before : i < chosen p initial
      · rw [if_pos before]
        apply readSlot_of_bytes entry (by omega : i < count p initial)
        intro k hk
        simpa only [outputByte,if_neg (by omega : i ≠ chosen p initial),
          if_neg (by omega : ¬(chosen p initial < i ∧ i ≤ count p initial))] using byte _ fit _ hk
      · rw [if_neg before]
        by_cases here : i = chosen p initial
        · rw [if_pos here]
          subst i
          apply slot_overwritten entry
          intro k hk
          simpa only [outputByte,if_true] using byte _ fit _ hk
        · rw [if_neg here]
          apply readSlot_of_bytes entry (by omega : i-1 < count p initial)
          intro k hk
          simpa only [outputByte,if_neg here,
            if_pos (by omega : chosen p initial < i ∧ i ≤ count p initial)] using byte _ fit _ hk
    · rw [if_neg room] at byte ⊢
      simp only
      apply List.ext_getElem (entries_count _ _ _ _)
      intro i _ hi
      have old : i < count p initial := by simpa only [orig] using hi
      have fit : i < 16 := by have h := entry.countBound; simp [capacity] at h; omega
      rw [entries_at _ _ _ _ _ hi,old_entry_at]
      apply readSlot_of_bytes entry old
      intro k hk
      exact byte i fit k hk

theorem reference_count {p : Placement} {initial t : Machine}
    (result : ByteResult p initial t) :
    mappedBytes (view p t) (countAddress initial) 8 =
      BitVec.ofNat 64 ((update (oldEntries p initial) (input p initial)).2.length) := by
  have orig : (oldEntries p initial).length = count p initial := by simp [oldEntries,entries]
  have bound : chosen p initial ≤ count p initial := chosen_bound p initial
  have countBits : mappedBytes (view p initial) (countAddress initial) 8 =
      BitVec.ofNat 64 (count p initial) := by simp [count]
  have value := result.2.1
  change mappedBytes (view p t) (countAddress initial) 8 =
    mappedBytes (view p initial) (countAddress initial) 8 +
      (match decideUpdate (oldEntries p initial) (input p initial).key with
       | .inserted _ => 1#64 | _ => 0#64) at value
  have shape : update (oldEntries p initial) (input p initial) =
      match decideUpdate (oldEntries p initial) (input p initial).key with
      | .full => (.full, oldEntries p initial)
      | .replaced i => (.replaced i, (oldEntries p initial).set i (input p initial))
      | .inserted i => (.inserted i, (oldEntries p initial).take i ++ input p initial :: (oldEntries p initial).drop i) := rfl
  rw [shape, outcome_native] at ⊢
  rw [outcome_native] at value
  by_cases same : matched p initial = true
  · rw [if_pos same] at value ⊢
    simpa [orig,countBits] using value
  · rw [if_neg same] at value ⊢
    by_cases room : count p initial < capacity
    · rw [if_pos room] at value ⊢
      simp only [List.length_append,List.length_take,List.length_cons,List.length_drop,orig,
        Nat.min_eq_left bound]
      have lengthEq : chosen p initial + (count p initial - chosen p initial + 1) = count p initial + 1 := by omega
      rw [lengthEq, BitVec.ofNat_add]
      simpa [countBits] using value
    · rw [if_neg room] at value ⊢
      simpa [orig,countBits] using value

end Discv5.EntrySet.RISCV64
