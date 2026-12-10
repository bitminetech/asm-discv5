import Proofs.Discv5SessionPutX86_64CompleteABI
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in read_word_unchanged)
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure PutPublicEq (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.rsp = t.regs.rsp
  link : continuation s = continuation t
  contextAddress : context s = context t
  identifierAddress : needle s = needle t
  endpointAddress : endpoint s = endpoint t
  tableAddress : table s = table t
  layout : ∀ i < slotCount, ((slotData s i).marker != 0#64) = ((slotData t i).marker != 0#64)
  idTests : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = true → idMatches s i = idMatches t i
  found : reference (slotData s) (request s) (endpointBytes s) = reference (slotData t) (request t) (endpointBytes t)

private theorem put_search_lower (slots : Nat → Slot) (needle ep : Nat → BitVec 8)
    (index count found : Nat) (located : search slots needle ep index count = some found) :
    index ≤ found := by
  induction count generalizing index with
  | zero => simp [search] at located
  | succ count ih =>
    simp only [search] at located
    split at located
    · exact Nat.le_of_eq (Option.some.inj located)
    · have next := ih (index + 1) located
      omega

private theorem put_probe_public {s t : Cpu} (pin : PutPublicEq s t) (i : Nat) (within : i < slotCount) :
    probeTrace s i = probeTrace t i := by
  have layout : occupied s.mem (slotAddress (table s) i) = occupied t.mem (slotAddress (table t) i) := pin.layout i within
  by_cases active : occupied s.mem (slotAddress (table s) i) = true
  · have idSame : fieldMatches s i false = fieldMatches t i false := pin.idTests i within active
    simp only [probeTrace, active, layout.symm, idSame]
    simp only [idTrace, endpointTrace, event, pin.pc, pin.tableAddress, pin.identifierAddress, pin.endpointAddress, spillAddress, pin.stack, readEvent]
  · have inactive : occupied s.mem (slotAddress (table s) i) = false := by
      cases h : occupied s.mem (slotAddress (table s) i) <;> simp_all
    simp only [probeTrace, inactive, layout.symm, Bool.false_eq_true, if_false]
    simp only [event, pin.pc, pin.tableAddress, readEvent]

private theorem put_scan_public {s t : Cpu} (pin : PutPublicEq s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : search (slotData s) (request s) (endpointBytes s) i count = search (slotData t) (request t) (endpointBytes t) i count) :
    scanTrace s i count = scanTrace t i count := by
  induction count generalizing i with
  | zero => simp [scanTrace, event, pin.pc]
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := put_probe_public pin i inside
    cases a : qualifies (request s) (endpointBytes s) (slotData s i) <;>
      cases b : qualifies (request t) (endpointBytes t) (slotData t i)
    · have rest : search (slotData s) (request s) (endpointBytes s) (i + 1) count =
          search (slotData t) (request t) (endpointBytes t) (i + 1) count := by
        simpa [search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event, pin.pc]
    · have no : search (slotData s) (request s) (endpointBytes s) (i + 1) count = some i := by
        simpa [search, a, b] using answer
      have := put_search_lower _ _ _ _ _ _ no
      omega
    · have no : search (slotData t) (request t) (endpointBytes t) (i + 1) count = some i := by
        simpa [search, a, b] using answer.symm
      have := put_search_lower _ _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event, pin.pc]

theorem put_public_result {s t : Cpu} (pin : PutPublicEq s t) : resultAddress s = resultAddress t := by
  rw [resultAddress, resultAddress, pin.found, pin.tableAddress]

theorem put_public_trace {s t : Cpu} (pin : PutPublicEq s t) : fullTrace s = fullTrace t := by
  have core := put_scan_public pin 0 slotCount (by simp) pin.found
  have first : prepareTrace s = prepareTrace t := by
    simp only [prepareTrace, prologueTrace, prologueEvent, spillAddress,
      pin.pc, pin.stack, pin.contextAddress, event, readEvent]
  have last : restoreTrace s = restoreTrace t := by
    simp only [restoreTrace, spillAddress, pin.pc, pin.stack, event, readEvent]
  simp only [fullTrace, first, core, last]

end Discv5.SessionFind.X86_64

namespace Discv5.SessionPut.X86_64
set_option linter.unusedSimpArgs false
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem find_input_public_view (s : Cpu)
    (ctx : ∀ i < 8, SpillApart s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i))
    (id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i))
    (slots : ∀ j < 256, ∀ i < 72,
      SpillApart s (Discv5.SessionFind.X86_64.slotAddress
        (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i)) :
    Discv5.SessionFind.X86_64.context (findInput s) = Discv5.SessionFind.X86_64.context s ∧
    Discv5.SessionFind.X86_64.needle (findInput s) = Discv5.SessionFind.X86_64.needle s ∧
    Discv5.SessionFind.X86_64.endpoint (findInput s) = Discv5.SessionFind.X86_64.endpoint s ∧
    Discv5.SessionFind.X86_64.table (findInput s) = Discv5.SessionFind.X86_64.table s ∧
    (∀ j < 256, (Discv5.SessionFind.X86_64.slotData (findInput s) j).marker = (Discv5.SessionFind.X86_64.slotData s j).marker ∧
      (∀ i < 32, (Discv5.SessionFind.X86_64.slotData (findInput s) j).identifier i = (Discv5.SessionFind.X86_64.slotData s j).identifier i) ∧
      (∀ i < 32, (Discv5.SessionFind.X86_64.slotData (findInput s) j).endpoint i = (Discv5.SessionFind.X86_64.slotData s j).endpoint i)) ∧
    (∀ i < 32, Discv5.SessionFind.X86_64.request (findInput s) i = Discv5.SessionFind.X86_64.request s i) ∧
    (∀ i < 32, Discv5.SessionFind.X86_64.endpointBytes (findInput s) i = Discv5.SessionFind.X86_64.endpointBytes s i) := by
  let f := findInput s
  have regs := find_input_registers s
  have context : Discv5.SessionFind.X86_64.context f = Discv5.SessionFind.X86_64.context s := by
    simp [Discv5.SessionFind.X86_64.context, f, regs.2.1]
  have needle : Discv5.SessionFind.X86_64.needle f = Discv5.SessionFind.X86_64.needle s := by
    simp [Discv5.SessionFind.X86_64.needle, f, regs.2.2.1]
  have endpoint : Discv5.SessionFind.X86_64.endpoint f = Discv5.SessionFind.X86_64.endpoint s := by
    simp [Discv5.SessionFind.X86_64.endpoint, f, regs.2.2.2.1]
  have table : Discv5.SessionFind.X86_64.table f = Discv5.SessionFind.X86_64.table s := by
    unfold Discv5.SessionFind.X86_64.table
    rw [context, find_input_word s _ ctx]
  have fields : ∀ j, 0 ≤ j → j < 0 + 256 →
      (Discv5.SessionFind.X86_64.slotData f j).marker = (Discv5.SessionFind.X86_64.slotData s j).marker ∧
      (∀ i < 32, (Discv5.SessionFind.X86_64.slotData f j).identifier i = (Discv5.SessionFind.X86_64.slotData s j).identifier i) ∧
      (∀ i < 32, (Discv5.SessionFind.X86_64.slotData f j).endpoint i = (Discv5.SessionFind.X86_64.slotData s j).endpoint i) := by
    intro j _ bound
    have bound' : j < 256 := by omega
    unfold Discv5.SessionFind.X86_64.slotData
    simp only [table]
    constructor
    · apply find_input_word
      intro i hi
      have h := slots j bound' (64 + i) (by omega)
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
    constructor
    · intro i hi
      apply find_input_read_away
      simpa using slots j bound' i (by omega)
    · intro i hi
      apply find_input_read_away
      have h := slots j bound' (32 + i) (by omega)
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  have ids : ∀ i < 32, Discv5.SessionFind.X86_64.request f i = Discv5.SessionFind.X86_64.request s i := by
    intro i hi
    unfold Discv5.SessionFind.X86_64.request
    rw [needle]
    exact find_input_read_away s _ (id i hi)
  have eps : ∀ i < 32, Discv5.SessionFind.X86_64.endpointBytes f i = Discv5.SessionFind.X86_64.endpointBytes s i := by
    intro i hi
    unfold Discv5.SessionFind.X86_64.endpointBytes
    rw [endpoint]
    exact find_input_read_away s _ (ep i hi)
  exact ⟨context, needle, endpoint, table, (fun j hj => fields j (by omega) (by omega)), ids, eps⟩


theorem find_inputs_public {a b : Cpu} {authorityA authorityB : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 h1 h2 : Discv5.Copy.X86_64.Grants} {stopA stopB : Address}
    (pa : StagePolicy authorityA g1 g2 stopA a) (pb : StagePolicy authorityB h1 h2 stopB b)
    (pub : Discv5.SessionPut.ExpectedX86_64.PublicInputs a b) :
    Discv5.SessionFind.X86_64.PutPublicEq (findInput a) (findInput b) := by
  let fa := findInput a
  let fb := findInput b
  have va := find_input_public_view a (fun i hi => (pa.ctx i hi).1) pa.id pa.endpoint
    (fun j hj i hi => (pa.slots j hj i hi).1)
  have vb := find_input_public_view b (fun i hi => (pb.ctx i hi).1) pb.id pb.endpoint
    (fun j hj i hi => (pb.slots j hj i hi).1)
  have hm (j : Nat) (hj : j < 256) :
      (Discv5.SessionFind.X86_64.slotData fa j).marker = (Discv5.SessionFind.X86_64.slotData fb j).marker :=
    (va.2.2.2.2.1 j hj).1 |>.trans ((pub.markers j hj).trans (vb.2.2.2.2.1 j hj).1.symm)
  have ids (j : Nat) (hj : j < 256) (used : (Discv5.SessionFind.X86_64.slotData fa j).marker ≠ 0#64) :
      ∀ i < 32, (Discv5.SessionFind.X86_64.slotData fa j).identifier i =
        (Discv5.SessionFind.X86_64.slotData fb j).identifier i := by
    intro i hi
    have usedA : (Discv5.SessionFind.X86_64.slotData a j).marker ≠ 0#64 := by
      rw [← (va.2.2.2.2.1 j hj).1]; exact used
    exact ((va.2.2.2.2.1 j hj).2.1 i hi).trans
      ((pub.identifier j hj usedA i hi).trans ((vb.2.2.2.2.1 j hj).2.1 i hi).symm)
  have eps (j : Nat) (hj : j < 256) (used : (Discv5.SessionFind.X86_64.slotData fa j).marker ≠ 0#64) :
      ∀ i < 32, (Discv5.SessionFind.X86_64.slotData fa j).endpoint i =
        (Discv5.SessionFind.X86_64.slotData fb j).endpoint i := by
    intro i hi
    have usedA : (Discv5.SessionFind.X86_64.slotData a j).marker ≠ 0#64 := by
      rw [← (va.2.2.2.2.1 j hj).1]; exact used
    exact ((va.2.2.2.2.1 j hj).2.2 i hi).trans
      ((pub.recordEndpoint j hj usedA i hi).trans ((vb.2.2.2.2.1 j hj).2.2 i hi).symm)
  have req (i : Nat) (hi : i < 32) : Discv5.SessionFind.X86_64.request fa i = Discv5.SessionFind.X86_64.request fb i :=
    (va.2.2.2.2.2.1 i hi).trans ((pub.request i hi).trans (vb.2.2.2.2.2.1 i hi).symm)
  have ep (i : Nat) (hi : i < 32) : Discv5.SessionFind.X86_64.endpointBytes fa i = Discv5.SessionFind.X86_64.endpointBytes fb i :=
    (va.2.2.2.2.2.2 i hi).trans ((pub.endpointBytes i hi).trans (vb.2.2.2.2.2.2 i hi).symm)
  have found : Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData fa)
      (Discv5.SessionFind.X86_64.request fa) (Discv5.SessionFind.X86_64.endpointBytes fa) =
      Discv5.SessionFind.reference (Discv5.SessionFind.X86_64.slotData fb)
      (Discv5.SessionFind.X86_64.request fb) (Discv5.SessionFind.X86_64.endpointBytes fb) := by
    unfold Discv5.SessionFind.reference
    exact search_occupied_congr _ _ _ _ _ _
      (fun j hj => ⟨hm j hj, ids j hj, eps j hj⟩) req ep 256 0 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, found⟩
  · simp [fa, fb, findInput, enteredFind, pub.pc]
  · simpa [fa, fb, (find_input_registers a).1, (find_input_registers b).1] using congrArg (fun x : Address => x - 64#64) pub.sp
  · simp [fa, fb, find_input_resume, pub.pc]
  · exact va.1.trans ((by simp [Discv5.SessionFind.X86_64.context, pub.scratch] : Discv5.SessionFind.X86_64.context a = Discv5.SessionFind.X86_64.context b).trans vb.1.symm)
  · exact va.2.1.trans ((by simp [Discv5.SessionFind.X86_64.needle, pub.id] : Discv5.SessionFind.X86_64.needle a = Discv5.SessionFind.X86_64.needle b).trans vb.2.1.symm)
  · exact va.2.2.1.trans ((by simp [Discv5.SessionFind.X86_64.endpoint, pub.endpoint] : Discv5.SessionFind.X86_64.endpoint a = Discv5.SessionFind.X86_64.endpoint b).trans vb.2.2.1.symm)
  · exact va.2.2.2.1.trans (pub.table.trans vb.2.2.2.1.symm)
  · intro i hi
    exact congrArg (fun x : Address => x != 0#64) (hm i hi)
  · intro i hi active
    have used : (Discv5.SessionFind.X86_64.slotData fa i).marker ≠ 0#64 := by
      change ((Discv5.SessionFind.X86_64.slotData fa i).marker != 0#64) = true at active
      simpa using active
    unfold Discv5.SessionFind.X86_64.idMatches
    have matchEq := byteEqual_bounded _ _ _ _ 32 (ids i hi used) req
    simpa [Discv5.SessionFind.identifierSize, fa, fb] using congrArg (fun x : Address => x == 1#64) matchEq


theorem actual_find_trace_public {a b ua ub : Cpu}
    {authorityA authorityB : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 h1 h2 : Discv5.Copy.X86_64.Grants} {stopA stopB : Address}
    {traceA traceB : List Discv5.SessionFind.X86_64.Access}
    (pa : StagePolicy authorityA g1 g2 stopA a) (pb : StagePolicy authorityB h1 h2 stopB b)
    (pub : Discv5.SessionPut.ExpectedX86_64.PublicInputs a b)
    (doneA : Discv5.SessionFind.X86_64.Completed (findInput a) ua traceA)
    (doneB : Discv5.SessionFind.X86_64.Completed (findInput b) ub traceB) : traceA = traceB := by
  have exactA := (Discv5.SessionFind.X86_64.verified_completed X86_64.discv5_equal.equal pa.findEntry doneA).2
  have exactB := (Discv5.SessionFind.X86_64.verified_completed X86_64.discv5_equal.equal pb.findEntry doneB).2
  exact exactA.trans ((Discv5.SessionFind.X86_64.put_public_trace (find_inputs_public pa pb pub)).trans exactB.symm)

end Discv5.SessionPut.X86_64
