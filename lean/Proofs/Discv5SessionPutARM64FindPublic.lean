import Proofs.Discv5SessionFindARM64Public
import Equal.Discv5SessionFindARM64
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.SessionFind Discv5.SessionFind.ARM64
open Discv5.Bucket.ARM64 (setupTrace saveTrace)

/-- Lookup observations depend on ID tests only for occupied slots. -/
structure FindPublicEq (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : (stack s).base = (stack t).base
  link : returnPC s = returnPC t
  contextAddress : context s = context t
  identifierAddress : needle s = needle t
  endpointAddress : endpoint s = endpoint t
  tableAddress : table s = table t
  layout : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = occupied t.mem (slotAddress (table t) i)
  idTests : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = true → idMatches s i = idMatches t i
  found : reference (slotData s) (request s) (endpointBytes s) = reference (slotData t) (request t) (endpointBytes t)

private theorem search_lower2 (slots : Nat → Discv5.SessionFind.Slot) (needle ep : Nat → BitVec 8)
    (index count found : Nat) (located : Discv5.SessionFind.search slots needle ep index count = some found) :
    index ≤ found := by
  induction count generalizing index with
  | zero => simp [Discv5.SessionFind.search] at located
  | succ count ih =>
    simp only [Discv5.SessionFind.search] at located
    split at located
    · exact Nat.le_of_eq (Option.some.inj located)
    · have next := ih (index + 1) located
      omega

private theorem probe_public2 {s t : State} (pin : FindPublicEq s t) (i : Nat) (within : i < slotCount) :
    probeTrace s i = probeTrace t i := by
  by_cases active : occupied s.mem (slotAddress (table s) i) = true
  · have idSame : fieldMatches s i false = fieldMatches t i false := pin.idTests i within active
    dsimp only [probeTrace]
    rw [pin.layout i within, idSame]
    simp only [idTrace, endpointTrace, event, pin.pc, pin.tableAddress, pin.identifierAddress, pin.endpointAddress]
  · have inactive : occupied s.mem (slotAddress (table s) i) = false := by
      cases h : occupied s.mem (slotAddress (table s) i) <;> simp_all
    have inactiveT : occupied t.mem (slotAddress (table t) i) = false := (pin.layout i within).symm.trans inactive
    simp only [probeTrace,inactive,inactiveT,Bool.false_eq_true,if_false]
    simp [event,pin.pc,pin.tableAddress]

private theorem scan_public2 {s t : State} (pin : FindPublicEq s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : Discv5.SessionFind.search (slotData s) (request s) (endpointBytes s) i count = Discv5.SessionFind.search (slotData t) (request t) (endpointBytes t) i count) :
    scanTrace s i count = scanTrace t i count := by
  induction count generalizing i with
  | zero => simp [scanTrace, event, pin.pc]
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := probe_public2 pin i inside
    cases a : Discv5.SessionFind.qualifies (request s) (endpointBytes s) (slotData s i) <;>
      cases b : Discv5.SessionFind.qualifies (request t) (endpointBytes t) (slotData t i)
    · have rest : Discv5.SessionFind.search (slotData s) (request s) (endpointBytes s) (i + 1) count =
          Discv5.SessionFind.search (slotData t) (request t) (endpointBytes t) (i + 1) count := by
        simpa [Discv5.SessionFind.search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event, pin.pc]
    · have no : Discv5.SessionFind.search (slotData s) (request s) (endpointBytes s) (i + 1) count = some i := by
        simpa [Discv5.SessionFind.search, a, b] using answer
      have := search_lower2 _ _ _ _ _ _ no
      omega
    · have no : Discv5.SessionFind.search (slotData t) (request t) (endpointBytes t) (i + 1) count = some i := by
        simpa [Discv5.SessionFind.search, a, b] using answer.symm
      have := search_lower2 _ _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event, pin.pc]

theorem find_public_trace2 {s t : State} (pin : FindPublicEq s t) : fullTrace s = fullTrace t := by
  have core := scan_public2 pin 0 slotCount (by simp) pin.found
  have stackBase : (Discv5.Bucket.ARM64.stack s).base = (Discv5.Bucket.ARM64.stack t).base := pin.stack
  have first : prepareTrace s = prepareTrace t := by
    unfold prepareTrace setupTrace
    simp only [saveTrace, stackBase, pin.pc, pin.contextAddress, event]
  have last : finishTrace s = finishTrace t := by
    unfold finishTrace
    simp only [restoreTrace, restoreEvent, pin.pc, pin.stack]
  simp only [fullTrace, first, core, last]

theorem find_checked_public2 {s t u v : State} {xs ys : List Access}
    (es : Entry s) (et : Entry t) (pub : FindPublicEq s t) (ds : Completed s u xs) (dt : Completed t v ys) :
    xs = ys ∧ u.readReg64 .x0 = v.readReg64 .x0 := by
  have traceS := (verified_completed ARM64.discv5_equal.equal es ds).2
  have traceT := (verified_completed ARM64.discv5_equal.equal et dt).2
  have resultS := ARM64.discv5_session_find.equal.reference s u xs es ds
  have resultT := ARM64.discv5_session_find.equal.reference t v ys et dt
  refine ⟨traceS.trans ((find_public_trace2 pub).trans traceT.symm),?_⟩
  apply resultS.trans
  apply Eq.trans _ resultT.symm
  simp [resultAddress,pub.found,pub.tableAddress]
end Discv5.SessionPut.ARM64
