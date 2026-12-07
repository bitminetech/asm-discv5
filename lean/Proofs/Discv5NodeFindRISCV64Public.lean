import Proofs.Discv5NodeFindRISCV64Run

namespace Discv5.NodeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem search_lower (slots : Nat → Slot) (needle : Nat → BitVec 8)
    (index count found : Nat) (located : search slots needle index count = some found) :
    index ≤ found := by
  induction count generalizing index with
  | zero => simp [search] at located
  | succ count ih =>
    simp only [search] at located
    split at located
    · exact Nat.le_of_eq (Option.some.inj located)
    · have next := ih (index + 1) located
      omega

private theorem probe_public {p q : Placement} {s t : Machine} {base : Address} (pin : PublicEq p q s t) (i : Nat) (within : i < slotCount) :
    probeTrace p s base i = probeTrace q t base i := by
  dsimp only [probeTrace]
  rw [pin.layout i within, pin.table, pin.needle]

private theorem scan_public {p q : Placement} {s t : Machine} {base : Address} (pin : PublicEq p q s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : search (slotData p s) (request p s) i count = search (slotData q t) (request q t) i count) :
    scanTrace p s base i count = scanTrace q t base i count := by
  induction count generalizing i with
  | zero => rfl
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := probe_public (base := base) pin i inside
    cases a : qualifies (request p s) (slotData p s i) <;>
      cases b : qualifies (request q t) (slotData q t i)
    · have rest : search (slotData p s) (request p s) (i + 1) count =
          search (slotData q t) (request q t) (i + 1) count := by
        simpa [search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event]
    · have no : search (slotData p s) (request p s) (i + 1) count = some i := by
        simpa [search, a, b] using answer
      have := search_lower _ _ _ _ _ no
      omega
    · have no : search (slotData q t) (request q t) (i + 1) count = some i := by
        simpa [search, a, b] using answer.symm
      have := search_lower _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event]

theorem public_result {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) :
    resultAddress p s = resultAddress q t := by
  rw [resultAddress, resultAddress, pin.found, pin.table]

theorem public_trace {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) (base : Address) :
    fullTrace p s base = fullTrace q t base := by
  have core := scan_public (base := base) pin 0 slotCount (by simp) pin.found
  have spill (i : Nat) : spillSlot s i = spillSlot t i := by
    change stackPointer s - 112#64 + BitVec.ofNat 64 (8 * i) =
      stackPointer t - 112#64 + BitVec.ofNat 64 (8 * i)
    rw [pin.stack]
  have savedEvents (n : Nat) (fit : n ≤ 13) : spillsTrace s base n fit = spillsTrace t base n fit := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [spillsTrace, ih (by omega), spill]
  have first : prepareTrace s base = prepareTrace t base := by
    simp only [prepareTrace, savedEvents, pin.context]
  have last : exitTrace s base = exitTrace t base := by
    simp only [exitTrace, restoreTrace, spill]
  simp only [fullTrace, first, core, last]

theorem peer_public {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (t : Machine) (stable : StableLoan p s t base)
    (stack : stackPointer s = stackPointer t) (back : link s = link t)
    (ctx : context s = context t) (query : needle s = needle t) : PublicEq p p s t := by
  have word : mappedBytes (view p t) (context t) 8 = mappedBytes (view p s) (context s) 8 := by
    rw [← ctx]
    exact mappedBytes_equal _ _ _ _ (fun i hi => stable.2 _ (.inr (.inl (.inl (context_span entry i hi)))))
  have tableEq : table p t = table p s := by
    unfold table statePointer
    rw [word]
  have flags (i : Nat) (inside : i < slotCount) :
      (slotData p t i).marker = (slotData p s i).marker := by
    unfold slotData
    rw [tableEq]
    have hit := table_span entry inside (off := 104) (width := 1) (by decide) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hit
    exact stable.2 _ (.inr (.inl (.inr (.inl hit))))
  have inputs (i : Nat) (inside : i < 32) : request p t i = request p s i := by
    unfold request
    rw [← query]
    exact stable.2 _ (.inr (.inl (.inr (.inr (region_contains_offset _ entry.needleValid i inside)))))
  have identifier (i : Nat) (inside : i < slotCount) (j : Nat) (within : j < 32) :
      (slotData p t i).identifier j = (slotData p s i).identifier j := by
    unfold slotData
    rw [tableEq]
    have hit := table_span entry inside (off := 0) (width := 32) (by decide) j within
    exact stable.2 _ (.inr (.inl (.inr (.inl hit))))
  have matching (i : Nat) (inside : i < slotCount) :
      qualifies (request p t) (slotData p t i) = qualifies (request p s) (slotData p s i) := by
    unfold qualifies identifierSize
    rw [flags i inside]
    have eq : (Discv5.Reference.byteEqual (slotData p t i).identifier (request p t) 32 == 1#64) =
        (Discv5.Reference.byteEqual (slotData p s i).identifier (request p s) 32 == 1#64) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      change (Discv5.Reference.byteEqual (slotData p t i).identifier (request p t) 32 = 1) ↔
        (Discv5.Reference.byteEqual (slotData p s i).identifier (request p s) 32 = 1)
      rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
      apply forall_congr'
      intro j
      apply imp_congr_right
      intro within
      rw [identifier i inside j within, inputs j within]
    rw [eq]
  have searchEq (i n : Nat) (fits : i + n ≤ slotCount) :
      search (slotData p t) (request p t) i n = search (slotData p s) (request p s) i n := by
    induction n generalizing i with
    | zero => simp only [search]
    | succ n ih => simp only [search, matching i (by omega), ih (i + 1) (by omega)]
  exact ⟨stack, back, ctx, query, tableEq.symm, fun i inside =>
    (congrArg (· != 0#8) (flags i inside)).symm, (searchEq 0 slotCount (by simp)).symm⟩

end Discv5.NodeFind.RISCV64
