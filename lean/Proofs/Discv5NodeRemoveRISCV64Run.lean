import Proofs.Discv5NodeRemoveRISCV64Round

namespace Discv5.Model.NodeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reference.NodeCount (Slot slots slotSize slotAddress resultAddress)
open Discv5.Reference.NodeRemove (scan scan_succ scan_index)

set_option maxRecDepth 20000

theorem slot_advance (table : Address) (i : Nat) :
    slotAddress table i + 448#64 = slotAddress table (i + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem remaining_sub (i : Nat) (inside : i < slots) :
    BitVec.ofNat 64 (slots - i) + (-1#64) = BitVec.ofNat 64 (slots - (i + 1)) := by
  rw [← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  unfold slots at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

def nextSite (i : Nat) : Fin 32 := if i + 1 = slots then 24 else 11

set_option linter.unusedSimpArgs false in
theorem advanceRound {place : Placement} {initial s : Machine} {base root : Address}
    {context table : Region} {i : Nat} {bucket : BitVec 8} {best : Option Nat}
    (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 21 s) (regs : RoundRegs s root bucket i best) (inside : i < slots) :
    ∃ t, FramedReplay place table base s (noAccess base [21, 22, 23]) t ∧
      Cursor place table initial base (nextSite i) t ∧ t.mem = s.mem ∧ RoundRegs t root bucket (i + 1) best := by
  have h22 := write21 env start _ regs.index
  let t22 := writeAdvanced base 21 s .x7 (slotAddress root (i + 1))
  have c22 : Cursor place table initial base 22 t22 := by simpa only [t22, slot_advance] using h22.2
  have h22' : FramedReplay place table base s [observationAt base (siteAt 21) none] t22 := by
    simpa only [t22, slot_advance] using h22.1
  have counter : t22.regs.get? .x28 = some (BitVec.ofNat 64 (slots - i)) := by
    simp [t22, written_read_other]
    exact regs.remaining
  have h23 := write22 env c22 _ counter
  let t23 := writeAdvanced base 22 t22 .x28 (BitVec.ofNat 64 (slots - (i + 1)))
  have c23 : Cursor place table initial base 23 t23 := by simpa only [remaining_sub i inside] using h23.2
  have h23' : FramedReplay place table base t22 [observationAt base (siteAt 22) none] t23 := by
    simpa only [remaining_sub i inside] using h23.1
  have counter' : t23.regs.get? .x28 = some (BitVec.ofNat 64 (slots - (i + 1))) :=
    written_read_next _ _ _ _ _ (by decide)
  have b24 := branch23 env c23 _ counter'
  have zero : BitVec.ofNat 64 (slots - (i + 1)) = 0#64 ↔ i + 1 = slots := by
    have inside' : i < 442 := inside
    have atMost : slots - (i + 1) < 2^64 := by unfold slots; omega
    constructor
    · intro h
      have v := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt atMost] at v
      unfold slots at *
      omega
    · intro h
      rw [h, Nat.sub_self]
  by_cases last : i + 1 = slots
  · have noBranch : ¬ (BitVec.ofNat 64 (slots - (i + 1)) ≠ 0#64) :=
      fun different => different (zero.mpr last)
    simp only [if_neg noBranch] at b24
    refine ⟨_, h22'.trans (h23'.trans b24.1), by simpa only [nextSite, last, if_true] using b24.2, rfl, ?_⟩
    constructor <;> simp [t23, t22, written_read_next, written_read_other, advanced_read] <;>
      first | exact regs.selected | exact regs.bucketReg
  · have taken : BitVec.ofNat 64 (slots - (i + 1)) ≠ 0#64 :=
      fun eq => last (zero.mp eq)
    simp only [if_pos taken] at b24
    refine ⟨_, h22'.trans (h23'.trans b24.1), by simpa only [nextSite, last, if_false] using b24.2, rfl, ?_⟩
    constructor <;> simp [t23, t22, written_read_next, written_read_other, branched_read] <;>
      first | exact regs.selected | exact regs.bucketReg

structure TableLease (context table : Region) (root : Address) : Prop where
  marker : ∀ i < slots, authorizes context table (slotAddress root i + 104#64) 1
  bucket : ∀ i < slots, authorizes context table (slotAddress root i + 105#64) 1
  added : ∀ i < slots, authorizes context table (slotAddress root i + 120#64) 8 ∧
    (slotAddress root i + 120#64).toNat % 8 = 0
  nonzero : ∀ i < slots, slotAddress root i ≠ 0#64


def roundTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8) (i : Nat) :=
  bodyTrace base table data bucket i (scan data bucket i) ++ noAccess base [21, 22, 23]

def scanTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8) (i fuel : Nat) :
    List Observation :=
  match fuel with
  | 0 => []
  | fuel + 1 => roundTrace base table data bucket i ++ scanTrace base table data bucket (i + 1) fuel

theorem mapping_eq {place : Placement} {s t : Machine} (memory : s.mem = t.mem) :
    place.mapping s = place.mapping t := by
  unfold Placement.mapping
  congr 1
  funext address
  unfold physicalByte
  rw [memory]

theorem scan_to_end {place : Placement} {initial s owner : Machine} {base root : Address} {bucket : BitVec 8}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (i fuel : Nat) (sum : i + fuel = slots) (memory : s.mem = owner.mem)
    (start : Cursor place table initial base (if fuel = 0 then 24 else 11) s)
    (lease : TableLease context table root)
    (regs : RoundRegs s root bucket i (scan (slotAt (place.mapping owner) root) bucket i)) :
    ∃ t, FramedReplay place table base s (scanTrace base root (slotAt (place.mapping owner) root) bucket i fuel) t ∧
      Cursor place table initial base 24 t ∧ t.mem = owner.mem ∧
      RoundRegs t root bucket slots (scan (slotAt (place.mapping owner) root) bucket slots) := by
  induction fuel generalizing i s with
  | zero =>
    have final : i = slots := by omega
    subst i
    exact ⟨s, .done s, start, memory, regs⟩
  | succ fuel ih =>
    have inside : i < slots := by omega
    have cursor : Cursor place table initial base 11 s := start
    have equal : place.mapping s = place.mapping owner := mapping_eq memory
    obtain ⟨mid, body, mCursor, mMem, mRegs⟩ := scan_body env cursor regs
      (lease.marker i inside) (lease.bucket i inside) (lease.added i inside).1 (lease.added i inside).2
      (fun j chosen => lease.added j (Nat.lt_trans (scan_index chosen) inside))
      (fun j chosen => lease.nonzero j (Nat.lt_trans (scan_index chosen) inside))
    simp only [equal] at body mRegs
    obtain ⟨next, advance, nextCursor, nextMem, nextRegs⟩ := advanceRound env mCursor mRegs inside
    have cursorNext : Cursor place table initial base (if fuel = 0 then 24 else 11) next := by
      have same : (i + 1 = slots) ↔ fuel = 0 := by omega
      simpa only [nextSite, same] using nextCursor
    rw [← scan_succ] at nextRegs
    obtain ⟨final, rest, finalCursor, finalMem, finalRegs⟩ :=
      ih (i + 1) (by omega) (nextMem.trans (mMem.trans memory)) cursorNext nextRegs
    exact ⟨final, (body.trans advance).trans rest, finalCursor, finalMem, finalRegs⟩

end Discv5.Model.NodeRemove.RISCV64
