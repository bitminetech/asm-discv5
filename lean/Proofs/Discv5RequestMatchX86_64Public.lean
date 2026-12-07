import Proofs.Discv5RequestMatchX86_64Run

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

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

private theorem guard_public {s t : Cpu} (pin : PublicEq s t) (i : Nat) (within : i < slotCount) :
    guardTrace s i = guardTrace t i ∧ eligible s i = eligible t i := by
  have occupancy : active s i = active t i := pin.occupancy i within
  have fields (site : Site) (off : Address) (n : Nat) : fieldEvent s site i off n = fieldEvent t site i off n := by
    simp only [fieldEvent, readEvent, pin.pc, pin.tableAddress]
  have events (site : Site) : event s.rip site = event t.rip site := by rw [pin.pc]
  cases occ : active s i
  · have eq : active t i = false := occupancy.symm.trans occ
    simp only [guardTrace, occ, eq, Bool.false_eq_true, if_false, List.append_nil, fields, events, eligible, Bool.false_and, and_true]
  · have occT : active t i = true := occupancy.symm.trans occ
    have kind : kindMatches s i = kindMatches t i := pin.kindTest i within occ
    cases kindCase : kindMatches s i
    · have kindT : kindMatches t i = false := kind.symm.trans kindCase
      simp only [guardTrace, occ, occT, if_pos rfl, kindCase, kindT, Bool.false_eq_true, if_false,
        List.append_nil, fields, events, eligible, Bool.false_and, Bool.true_and, and_true]
    · have kindT : kindMatches t i = true := kind.symm.trans kindCase
      have idEq : idWordMatches s i = idWordMatches t i :=
        pin.requestTest i within occ (beq_iff_eq.mp kindCase)
      simp only [guardTrace, occ, occT, if_pos rfl, kindCase, kindT, fields, events,
        eligible, Bool.true_and, idEq, and_true]

private theorem probe_public {s t : Cpu} (pin : PublicEq s t) (i : Nat) (within : i < slotCount) :
    probeTrace s i = probeTrace t i := by
  obtain ⟨guard, passed⟩ := guard_public pin i within
  have first : nodeTrace s i = nodeTrace t i := by
    simp only [nodeTrace, compareAddress, compareQuery, pin.pc, pin.nodeAddress, pin.tableAddress, Bool.false_eq_true,
      if_false, callEvent, spillAddress, pin.stack]
  have second : endpointTrace s i = endpointTrace t i := by
    simp only [endpointTrace, compareAddress, compareQuery, pin.pc, pin.endpointAddress, pin.tableAddress, Bool.true_eq,
      if_true, callEvent, spillAddress, pin.stack]
  unfold probeTrace
  rw [guard, first, second]
  cases run : eligible s i
  · rw [← passed, run]
    simp only [Bool.false_eq_true, if_false]
  · have split := Bool.and_eq_true_iff.mp (show ((active s i && kindMatches s i) && idWordMatches s i) = true from run)
    have fields := Bool.and_eq_true_iff.mp split.1
    have ids := pin.idTest i within fields.1 (beq_iff_eq.mp fields.2) (beq_iff_eq.mp split.2)
    rw [← passed, run, ids]

private theorem scan_public {s t : Cpu} (pin : PublicEq s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : search (slotData s) (query s) i count = search (slotData t) (query t) i count) :
    scanTrace s i count = scanTrace t i count := by
  induction count generalizing i with
  | zero => simp [scanTrace, event, pin.pc]
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := probe_public pin i inside
    cases a : qualifies (query s) (slotData s i) <;>
      cases b : qualifies (query t) (slotData t i)
    · have rest : search (slotData s) (query s) (i + 1) count =
          search (slotData t) (query t) (i + 1) count := by
        simpa [search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event, pin.pc]
    · have no : search (slotData s) (query s) (i + 1) count = some i := by
        simpa [search, a, b] using answer
      have := search_lower _ _ _ _ _ no
      omega
    · have no : search (slotData t) (query t) (i + 1) count = some i := by
        simpa [search, a, b] using answer.symm
      have := search_lower _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event, pin.pc]

theorem public_result {s t : Cpu} (pin : PublicEq s t) : resultAddress s = resultAddress t := by
  rw [resultAddress, resultAddress, pin.found, pin.tableAddress]

theorem public_trace {s t : Cpu} (pin : PublicEq s t) : fullTrace s = fullTrace t := by
  have core := scan_public pin 0 slotCount (by simp) pin.found
  have first : prepareTrace s = prepareTrace t := by
    simp only [prepareTrace, prologueTrace, prologueEvent, spillAddress,
      pin.pc, pin.stack, pin.contextAddress, event, readEvent]
  have last : restoreTrace s = restoreTrace t := by
    simp only [restoreTrace, spillAddress, pin.pc, pin.stack, event, readEvent]
  simp only [fullTrace, first, core, last]

private theorem table_pos {a : Authority} {s : Cpu} (entry : Entry a s) {i off : Nat}
    (inside : i < slotCount) (fit : off < slotSize) :
    (tableLoan s).Contains (slotAddress (table s) i + BitVec.ofNat 64 off) := by
  have hit := table_span entry inside (off := off) (width := 1) (by omega) 0 (by decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit

theorem peer_public {a : Authority} {s : Cpu} (entry : Entry a s) (other : Mem)
    (stable : StableLoan s other) : PublicEq s {s with mem := other} := by
  let t := {s with mem := other}
  have stateWord : other.readSize .q (context s) = s.mem.readSize .q (context s) := by
    apply read_word_unchanged
    intro i inside
    exact stable _ (.inr (.inl (offset_in (context_valid entry) inside)))
  have returnWord : other.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply read_word_unchanged
    intro i inside
    exact stable _ (.inr (.inr (.inr (.inr (.inr (.inr (offset_in entry.returnSlotValid inside)))))))
  have tableEq : table t = table s := by
    unfold table
    change other.readSize .q (context s) + BitVec.ofNat 64 requestsOffset = _
    rw [stateWord]
  have meta8 (index off : Nat) (inside : index < slotCount) (fit : off < slotSize) :
      other.read (slotAddress (table s) index + BitVec.ofNat 64 off) =
        s.mem.read (slotAddress (table s) index + BitVec.ofNat 64 off) :=
    stable _ (.inr (.inr (.inr (.inr (.inl (table_pos entry inside fit))))))
  have marker (i : Nat) (inside : i < slotCount) : (slotData t i).marker = (slotData s i).marker := by
    unfold slotData
    rw [tableEq]
    exact meta8 i 124 inside (by decide)
  have kind (i : Nat) (inside : i < slotCount) : (slotData t i).kind = (slotData s i).kind := by
    unfold slotData
    rw [tableEq]
    exact meta8 i 125 inside (by decide)
  have rid (i : Nat) (inside : i < slotCount) : (slotData t i).requestId = (slotData s i).requestId := by
    unfold slotData
    rw [tableEq]
    apply read_word_unchanged
    intro j within
    exact stable _ (.inr (.inr (.inr (.inr (.inl (table_span entry inside (off := 104) (width := 8) (by decide) j within))))))
  have idByte (i : Nat) (within : i < comparedSize) : (query t).nodeId i = (query s).nodeId i :=
    stable _ (.inr (.inr (.inl (offset_in entry.idValid within))))
  have epByte (i : Nat) (within : i < comparedSize) : (query t).endpoint i = (query s).endpoint i :=
    stable _ (.inr (.inr (.inr (.inl (offset_in (endpoint_valid entry) within)))))
  have slotId (i : Nat) (inside : i < slotCount) (j : Nat) (within : j < comparedSize) :
      (slotData t i).nodeId j = (slotData s i).nodeId j := by
    unfold slotData
    rw [tableEq]
    exact meta8 i j inside (by unfold comparedSize slotSize at *; omega)
  have slotEp (i : Nat) (inside : i < slotCount) (j : Nat) (within : j < comparedSize) :
      (slotData t i).endpoint j = (slotData s i).endpoint j := by
    unfold slotData
    rw [tableEq]
    exact stable _ (.inr (.inr (.inr (.inr (.inl
      (table_span entry inside (off := 72) (width := comparedSize) (by decide) j within))))))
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
  have ids (i : Nat) (inside : i < slotCount) : idMatch (query t) (slotData t i) = idMatch (query s) (slotData s i) :=
    equalInputs (slotId i inside) idByte
  have eps (i : Nat) (inside : i < slotCount) :
      endpointMatch (query t) (slotData t i) = endpointMatch (query s) (slotData s i) :=
    equalInputs (slotEp i inside) epByte
  have qualify (i : Nat) (inside : i < slotCount) :
      qualifies (query t) (slotData t i) = qualifies (query s) (slotData s i) := by
    unfold qualifies
    rw [marker i inside, kind i inside, rid i inside, ids i inside, eps i inside]
    rfl
  have searchEq (i n : Nat) (fits : i + n ≤ slotCount) :
      search (slotData t) (query t) i n = search (slotData s) (query s) i n := by
    induction n generalizing i with
    | zero => simp only [search]
    | succ n ih => simp only [search, qualify i (by omega), ih (i + 1) (by omega)]
  refine ⟨rfl, rfl, returnWord.symm, rfl, rfl, rfl, tableEq.symm, ?_, ?_, ?_, ?_, (searchEq 0 slotCount (by simp)).symm⟩
  · intro i inside
    rw [marker i inside]
  · intro i inside _
    rw [kind i inside]
    rfl
  · intro i inside _ _
    rw [rid i inside]
    rfl
  · intro i inside _ _ _
    exact (ids i inside).symm

end Discv5.RequestMatch.X86_64
