import Proofs.Discv5CandidateInsertRISCV64Install

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)
open Discv5.ChallengeFind.RISCV64 (patch_word_byte)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem patch_outside_loan {p : Placement} {s t : Machine} {base a dst value : Address}
    (entry : Entry p s base) {target : Region} (contains : Span target dst 8)
    (width : ∀ j < 8, Writable s (dst + BitVec.ofNat 64 j)) (aligned : dst.toNat % 8 = 0)
    (outside : ¬target.Contains a) (legal : Readable p s a ∨ Writable s a) :
    (patchWord t (p.physical dst) value).mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? := by
  apply patch_word_outside
  intro j fits same
  rw [← entry.platform.contiguous _ width aligned j fits] at same
  have apart : dst + BitVec.ofNat 64 j ≠ a := fun hit => outside (hit ▸ contains j fits)
  exact entry.platform.backingSeparate _ _ apart (width j fits) legal same.symm

theorem patch_mapped_bytes {p : Placement} {s t : Machine} {base dst : Address}
    (entry : Entry p s base) (value : Address)
    (width : ∀ j < 8, Writable s (dst + BitVec.ofNat 64 j)) (aligned : dst.toNat % 8 = 0) :
    mappedBytes (view p (patchWord t (p.physical dst) value)) dst 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p (patchWord t (p.physical dst) value)) dst (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change (((patchWord t (p.physical dst) value).mem[(p.physical (dst + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [entry.platform.contiguous _ width aligned _ byteFits, patch_word_byte _ _ _ _ byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

theorem table_count_separate {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < capacity) : (⟨countAddress s,8⟩ : Region).Disjoint ⟨slot s i,112⟩ := by
  intro a countHit slotHit
  change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 8 at countHit
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112 at slotHit
  rw [count_nat entry] at countHit
  rw [slot_nat entry fit] at slotHit
  omega

theorem clear_slot_state {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 63 i t) (fit : i < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 64 i u ∧
      mappedBytes (view p u) (slot s i + 104#64) 8 = 0 ∧
      (∀ a, ¬(⟨slot s i + 104#64,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  have width : ∀ j < 8, Writable s (slot s i + 104#64 + BitVec.ofNat 64 j) :=
    fun j yes => .inr (.inr (slot_span entry fit (off := 104) (n := 8) (by decide) j yes))
  have span : Span ⟨slot s i + 104#64,8⟩ (slot s i + 104#64) 8 := by
    intro j fits
    apply offset_in_region _ fits
    have valid := slot_valid entry fit
    change (slot s i).toNat + 112 ≤ 2^64 at valid
    change (slot s i + 104#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨run, cursor⟩ := ready.cursor.storeAt (j := (64 : SiteIndex)) entry .zero .x21 (slot s i) 0 104
    (by simpa [prepared, Gpr.read, read_put_other] using ready.slotReg) rfl width (slot_state_aligned entry fit) rfl rfl
  let storage := patchWord (prepared base 63 t) (p.physical (slot s i + 104#64)) 0
  let u := put storage .PC (sitePC base 64)
  have memoryFrame (a : Address) (outside : ¬(⟨slot s i+104#64,8⟩ : Region).Contains a)
      (legal : Readable p s a ∨ Writable s a) :
      u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? :=
    patch_outside_loan entry span width (slot_state_aligned entry fit) outside legal
  have spills : SpillIntact p s u := by
    intro a inside
    have outside : ¬(⟨slot s i+104#64,8⟩ : Region).Contains a := by
      intro stored
      exact entry.stackSeparate a (.inl inside) (table_within_lookup entry (slot_in_table entry fit (by
        have h := slot_valid entry fit
        change (slot s i).toNat + 112 ≤ 2^64 at h
        change (slot s i + 104#64).toNat ≤ a.toNat ∧ a.toNat < (slot s i + 104#64).toNat + 8 at stored
        rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)] at stored
        change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
        omega)))
    exact (memoryFrame a outside (.inr (.inl inside))).trans (ready.spills a inside)
  refine ⟨_, u, run, ⟨cursor, spills, ?_, ?_⟩, patch_mapped_bytes entry 0 width (slot_state_aligned entry fit), memoryFrame⟩
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.lookupReg
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.slotReg


theorem clear_slot_state_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 63 i t) (fit : i < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 64 i u ∧
      mappedBytes (view p u) (slot s i + 104#64) 8 = 0 ∧
      (∀ a, ¬(⟨slot s i + 104#64,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length = 1 := by
  have width : ∀ j < 8, Writable s (slot s i + 104#64 + BitVec.ofNat 64 j) :=
    fun j yes => .inr (.inr (slot_span entry fit (off := 104) (n := 8) (by decide) j yes))
  have span : Span ⟨slot s i + 104#64,8⟩ (slot s i + 104#64) 8 := by
    intro j fits
    apply offset_in_region _ fits
    have valid := slot_valid entry fit
    change (slot s i).toNat + 112 ≤ 2^64 at valid
    change (slot s i + 104#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨run, cursor⟩ := ready.cursor.storeAt (j := (64 : SiteIndex)) entry .zero .x21 (slot s i) 0 104
    (by simpa [prepared, Gpr.read, read_put_other] using ready.slotReg) rfl width (slot_state_aligned entry fit) rfl rfl
  let storage := patchWord (prepared base 63 t) (p.physical (slot s i + 104#64)) 0
  let u := put storage .PC (sitePC base 64)
  have memoryFrame (a : Address) (outside : ¬(⟨slot s i+104#64,8⟩ : Region).Contains a)
      (legal : Readable p s a ∨ Writable s a) :
      u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? :=
    patch_outside_loan entry span width (slot_state_aligned entry fit) outside legal
  have spills : SpillIntact p s u := by
    intro a inside
    have outside : ¬(⟨slot s i+104#64,8⟩ : Region).Contains a := by
      intro stored
      exact entry.stackSeparate a (.inl inside) (table_within_lookup entry (slot_in_table entry fit (by
        have h := slot_valid entry fit
        change (slot s i).toNat + 112 ≤ 2^64 at h
        change (slot s i + 104#64).toNat ≤ a.toNat ∧ a.toNat < (slot s i + 104#64).toNat + 8 at stored
        rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)] at stored
        change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
        omega)))
    exact (memoryFrame a outside (.inr (.inl inside))).trans (ready.spills a inside)
  refine ⟨_, u, run, ⟨cursor, spills, ?_, ?_⟩, patch_mapped_bytes entry 0 width (slot_state_aligned entry fit), memoryFrame, rfl⟩
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.lookupReg
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.slotReg

end Discv5.CandidateInsert.RISCV64
