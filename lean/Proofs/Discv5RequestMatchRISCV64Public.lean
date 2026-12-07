import Proofs.Discv5RequestMatchRISCV64Run

namespace Discv5.RequestMatch.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem search_lower (slots : Nat → Slot) (needle : Query)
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

private theorem guard_public {p q : Placement} {s t : Machine} {base : Address} (pin : PublicEq p q s t) (i : Nat) (within : i < slotCount) :
    guardTrace p s base i = guardTrace q t base i ∧ eligible p s i = eligible q t i := by
  have occupancy : active p s i = active q t i := pin.occupancy i within
  have fields (site : Fin 60) (off : Address)  : fieldEvent p s base site i off = fieldEvent q t base site i off := by
    simp only [fieldEvent, pin.table]
  cases occ : active p s i
  · have eq : active q t i = false := occupancy.symm.trans occ
    simp only [guardTrace, occ, eq, Bool.false_eq_true, if_false, List.append_nil, fields, eligible, Bool.false_and, and_true]
  · have occT : active q t i = true := occupancy.symm.trans occ
    have kind : kindMatches p s i = kindMatches q t i := pin.kindTest i within occ
    cases kindCase : kindMatches p s i
    · have kindT : kindMatches q t i = false := kind.symm.trans kindCase
      simp only [guardTrace, occ, occT, if_pos rfl, kindCase, kindT, Bool.false_eq_true, if_false,
        List.append_nil, fields, eligible, Bool.false_and, Bool.true_and, and_true]
    · have kindT : kindMatches q t i = true := kind.symm.trans kindCase
      have idEq : idWordMatches p s i = idWordMatches q t i :=
        pin.requestTest i within occ (beq_iff_eq.mp kindCase)
      simp only [guardTrace, occ, occT, if_pos rfl, kindCase, kindT, fields,
        eligible, Bool.true_and, idEq, and_true]

private theorem probe_public {p q : Placement} {s t : Machine} {base : Address} (pin : PublicEq p q s t) (i : Nat) (within : i < slotCount) :
    probeTrace p s base i = probeTrace q t base i := by
  obtain ⟨guard, passed⟩ := guard_public (base := base) pin i within
  have first : nodeTrace p s base i = nodeTrace q t base i := by
    simp only [nodeTrace, compareAddress, compareQuery, pin.nodeAddress, pin.table, Bool.false_eq_true, if_false]
  have second : endpointTrace p s base i = endpointTrace q t base i := by
    simp only [endpointTrace, compareAddress, compareQuery, pin.endpointAddress, pin.table, Bool.true_eq, if_true]
  unfold probeTrace
  rw [guard, first, second]
  cases run : eligible p s i
  · rw [← passed, run]
    simp only [Bool.false_eq_true, if_false]
  · have split := Bool.and_eq_true_iff.mp (show ((active p s i && kindMatches p s i) && idWordMatches p s i) = true from run)
    have fields := Bool.and_eq_true_iff.mp split.1
    have ids := pin.idTest i within fields.1 (beq_iff_eq.mp fields.2) (beq_iff_eq.mp split.2)
    rw [← passed, run, ids]

private theorem scan_public {p q : Placement} {s t : Machine} {base : Address} (pin : PublicEq p q s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : search (slotData p s) (query p s) i count = search (slotData q t) (query q t) i count) :
    scanTrace p s base i count = scanTrace q t base i count := by
  induction count generalizing i with
  | zero => rfl
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := probe_public (base := base) pin i inside
    cases a : qualifies (query p s) (slotData p s i) <;>
      cases b : qualifies (query q t) (slotData q t i)
    · have rest : search (slotData p s) (query p s) (i + 1) count =
          search (slotData q t) (query q t) (i + 1) count := by
        simpa [search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event]
    · have no : search (slotData p s) (query p s) (i + 1) count = some i := by
        simpa [search, a, b] using answer
      have := search_lower _ _ _ _ _ no
      omega
    · have no : search (slotData q t) (query q t) (i + 1) count = some i := by
        simpa [search, a, b] using answer.symm
      have := search_lower _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event]

theorem public_result {p q : Placement} {s t : Machine} (pin : PublicEq p q s t) : resultAddress p s = resultAddress q t := by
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
    (ctx : context s = context t) (node : nodeId s = nodeId t) (ep : endpoint s = endpoint t)
    (sameKind : (query p s).kind = (query p t).kind) (sameId : (query p s).requestId = (query p t).requestId) :
    PublicEq p p s t := by
  have word : mappedBytes (view p t) (context t) 8 = mappedBytes (view p s) (context s) 8 := by
    rw [← ctx]
    exact mappedBytes_equal _ _ _ _ (fun i hi => stable.2 _ (.inr (.inl (.inl (context_span entry i hi)))))
  have tableEq : table p t = table p s := by
    unfold table statePointer
    rw [word]
  have meta8 (index off : Nat) (inside : index < slotCount) (fit : off < slotSize) :
      (view p t).byteAt (slotAddress (table p s) index + BitVec.ofNat 64 off) =
        (view p s).byteAt (slotAddress (table p s) index + BitVec.ofNat 64 off) :=
    stable.2 _ (.inr (.inl (.inr (.inl (table_point entry inside fit)))))
  have marker (i : Nat) (inside : i < slotCount) : (slotData p t i).marker = (slotData p s i).marker := by
    unfold slotData
    rw [tableEq]
    exact meta8 i 124 inside (by decide)
  have kind (i : Nat) (inside : i < slotCount) : (slotData p t i).kind = (slotData p s i).kind := by
    unfold slotData
    rw [tableEq]
    exact meta8 i 125 inside (by decide)
  have rid (i : Nat) (inside : i < slotCount) : (slotData p t i).requestId = (slotData p s i).requestId := by
    unfold slotData
    rw [tableEq]
    exact mappedBytes_equal _ _ _ _ (fun j hj =>
      stable.2 _ (.inr (.inl (.inr (.inl (table_span entry inside (off := 104) (width := 8) (by decide) j hj))))))
  have idByte (i : Nat) (within : i < comparedSize) : (query p t).nodeId i = (query p s).nodeId i := by
    unfold query
    rw [← node]
    exact stable.2 _ (.inr (.inl (.inr (.inr (.inl (region_contains_offset _ entry.idValid i within))))))
  have epByte (i : Nat) (within : i < comparedSize) : (query p t).endpoint i = (query p s).endpoint i := by
    unfold query
    rw [← ep]
    exact stable.2 _ (.inr (.inl (.inr (.inr (.inr (region_contains_offset _ (endpoint_valid entry) i within))))))
  have slotId (i : Nat) (inside : i < slotCount) (j : Nat) (within : j < comparedSize) :
      (slotData p t i).nodeId j = (slotData p s i).nodeId j := by
    unfold slotData
    rw [tableEq]
    exact meta8 i j inside (by unfold comparedSize slotSize at *; omega)
  have slotEp (i : Nat) (inside : i < slotCount) (j : Nat) (within : j < comparedSize) :
      (slotData p t i).endpoint j = (slotData p s i).endpoint j := by
    unfold slotData
    rw [tableEq]
    exact stable.2 _ (.inr (.inl (.inr (.inl
      (table_span entry inside (off := 72) (width := comparedSize) (by decide) j within)))))
  have equalInputs {a b c d : Nat → BitVec 8} (aEq : ∀ i < comparedSize, a i = c i)
      (bEq : ∀ i < comparedSize, b i = d i) :
      (Discv5.Reference.byteEqual a b comparedSize == 1#64) =
        (Discv5.Reference.byteEqual c d comparedSize == 1#64) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    change (Discv5.Reference.byteEqual a b comparedSize = 1) ↔
      (Discv5.Reference.byteEqual c d comparedSize = 1)
    rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro within
    rw [aEq j within, bEq j within]
  have ids (i : Nat) (inside : i < slotCount) : idMatch (query p t) (slotData p t i) = idMatch (query p s) (slotData p s i) :=
    equalInputs (slotId i inside) idByte
  have eps (i : Nat) (inside : i < slotCount) :
      endpointMatch (query p t) (slotData p t i) = endpointMatch (query p s) (slotData p s i) :=
    equalInputs (slotEp i inside) epByte
  have qualify (i : Nat) (inside : i < slotCount) :
      qualifies (query p t) (slotData p t i) = qualifies (query p s) (slotData p s i) := by
    unfold qualifies
    rw [marker i inside, kind i inside, rid i inside, ids i inside, eps i inside, ← sameKind, ← sameId]
  have searchEq (i n : Nat) (fits : i + n ≤ slotCount) :
      search (slotData p t) (query p t) i n = search (slotData p s) (query p s) i n := by
    induction n generalizing i with
    | zero => simp only [search]
    | succ n ih => simp only [search, qualify i (by omega), ih (i + 1) (by omega)]
  refine ⟨stack, back, ctx, node, ep, tableEq.symm, ?_, ?_, ?_, ?_, (searchEq 0 slotCount (by simp)).symm⟩
  · intro i inside
    rw [marker i inside]
  · intro i inside _
    rw [kind i inside, ← sameKind]
  · intro i inside _ _
    rw [rid i inside, ← sameId]
  · intro i inside _ _ _
    exact (ids i inside).symm

end Discv5.RequestMatch.RISCV64
