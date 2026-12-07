import Proofs.Discv5NodeFindARM64Run

namespace Discv5.NodeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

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

private theorem probe_public {s t : State} (pin : PublicEq s t) (i : Nat) (within : i < slotCount) :
    probeTrace s i = probeTrace t i := by
  dsimp only [probeTrace]
  rw [pin.layout i within, pin.pc, pin.tableAddress, pin.identifierAddress]

private theorem scan_public {s t : State} (pin : PublicEq s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : search (slotData s) (request s) i count = search (slotData t) (request t) i count) :
    scanTrace s i count = scanTrace t i count := by
  induction count generalizing i with
  | zero => simp [scanTrace, event, pin.pc]
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := probe_public pin i inside
    cases a : qualifies (request s) (slotData s i) <;>
      cases b : qualifies (request t) (slotData t i)
    · have rest : search (slotData s) (request s) (i + 1) count =
          search (slotData t) (request t) (i + 1) count := by
        simpa [search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event, pin.pc]
    · have no : search (slotData s) (request s) (i + 1) count = some i := by
        simpa [search, a, b] using answer
      have := search_lower _ _ _ _ _ no
      omega
    · have no : search (slotData t) (request t) (i + 1) count = some i := by
        simpa [search, a, b] using answer.symm
      have := search_lower _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event, pin.pc]

theorem public_result {s t : State} (pin : PublicEq s t) : resultAddress s = resultAddress t := by
  rw [resultAddress, resultAddress, pin.found, pin.tableAddress]

theorem public_trace {s t : State} (pin : PublicEq s t) : fullTrace s = fullTrace t := by
  have core := scan_public pin 0 slotCount (by simp) pin.found
  have stackBase : (Discv5.Bucket.ARM64.stack s).base = (Discv5.Bucket.ARM64.stack t).base := pin.stack
  have first : prepareTrace s = prepareTrace t := by
    unfold prepareTrace setupTrace
    simp only [saveTrace, stackBase, pin.pc, pin.contextAddress, event]
  have last : finishTrace s = finishTrace t := by
    unfold finishTrace
    simp only [restoreTrace, restoreEvent, pin.pc, pin.stack]
  simp only [fullTrace, first, core, last]

private theorem read8_same (m n : Memory) (a : Address) (same : m.cells a = n.cells a) :
    m.read8 a = n.read8 a :=
  congrArg (fun c => match c with | some (_, v) => v | none => 0#8) same

theorem peer_public {s : State} (entry : Entry s) (other : Memory) (stable : StableLoan s other) :
    PublicEq s {s with mem := other} := by
  let t := {s with mem := other}
  have stateWord : other.read64 (context s) = s.mem.read64 (context s) := by
    apply read64_same
    intro i inside
    exact stable _ (Or.inr (Or.inl (offset_in (context_valid entry) inside)))
  have tableEq : table t = table s := by
    unfold table
    change other.read64 (context s) + BitVec.ofNat 64 nodesOffset = _
    rw [stateWord]
  have flags (i : Nat) (inside : i < slotCount) :
      (slotData t i).marker = (slotData s i).marker := by
    unfold slotData readSlot
    rw [tableEq]
    exact read8_same _ _ _ (stable _ (Or.inr (Or.inr (Or.inr (Or.inl (table_byte entry inside (off := 104) (by decide)))))))
  have inputs (i : Nat) (inside : i < 32) : request t i = request s i :=
    read8_same _ _ _ (stable _ (Or.inr (Or.inr (Or.inl (offset_in entry.needleValid inside)))))
  have identifier (i : Nat) (inside : i < slotCount) (j : Nat) (within : j < 32) :
      (slotData t i).identifier j = (slotData s i).identifier j := by
    unfold slotData readSlot
    rw [tableEq]
    exact read8_same _ _ _ (stable _ (Or.inr (Or.inr (Or.inr
      (Or.inl (table_span entry inside (off := 0) (w := 32) (by decide) j within))))))
  have matching (i : Nat) (inside : i < slotCount) :
      qualifies (request t) (slotData t i) = qualifies (request s) (slotData s i) := by
    unfold qualifies identifierSize
    rw [flags i inside]
    have equalByte :
        (Discv5.Reference.byteEqual (slotData t i).identifier (request t) 32 == 1#64) =
          (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 == 1#64) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      change (Discv5.Reference.byteEqual (slotData t i).identifier (request t) 32 = 1) ↔
        (Discv5.Reference.byteEqual (slotData s i).identifier (request s) 32 = 1)
      rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
      apply forall_congr'
      intro j
      apply imp_congr_right
      intro within
      rw [identifier i inside j within, inputs j within]
    rw [equalByte]
  have searchEq (i n : Nat) (fits : i + n ≤ slotCount) :
      search (slotData t) (request t) i n = search (slotData s) (request s) i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [search, matching i (by omega), ih (i + 1) (by omega)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, tableEq.symm, fun i inside =>
    (congrArg (· != 0#8) (flags i inside)).symm, (searchEq 0 slotCount (by simp)).symm⟩

end Discv5.NodeFind.ARM64
