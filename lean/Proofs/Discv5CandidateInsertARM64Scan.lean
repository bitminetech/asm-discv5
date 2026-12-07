import Proofs.Discv5CandidateInsertARM64Closer

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

def nearerAt (initial : State) (index : Nat) : Bool :=
  nearer (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (readSlot initial index)

private theorem nearer_test {initial before s : State} {i : Nat} (comparison : CloserReturned initial before i s) :
    (!(s.readReg64 .x0 == 0#64)) = nearerAt initial i := by
  unfold nearerAt
  rw [nearer_eq_closer, comparison.value]
  let value := Reference.Closer.compare (identifier initial.mem (node initial))
    (identifier initial.mem (slot initial i)) (identifier initial.mem (lookup initial))
  change (!(value == 0#64)) = (value == 1#64)
  unfold value Reference.Closer.compare
  dsimp
  split <;> rfl

def probeNext (initial : State) (i : Nat) : Site := if nearerAt initial i then 33 else 22
def probeIndex (initial : State) (i : Nat) : Nat := if nearerAt initial i then i else i + 1

def finishProbeTrace (initial : State) (i : Nat) : List Access :=
  event initial.pc 30 :: if nearerAt initial i then [] else [event initial.pc 31, event initial.pc 32]

theorem finish_probe {initial before s : State} {i : Nat} (entry : Entry initial)
    (compared : CloserReturned initial before i s) :
    ∃ t, Replay initial.pc (returnPC initial) s (finishProbeTrace initial i) t ∧
      OrderCursor initial before (probeNext initial i) (probeIndex initial i) t := by
  have pick := nearer_test compared
  by_cases closer : nearerAt initial i = true
  · have taken := compared.scan.cursor.cbnz (j := 33) entry 12 true rfl (pick.trans closer) rfl
    simp only [finishProbeTrace, probeNext, probeIndex, closer, if_true]
    exact ⟨_, taken.1, ⟨taken.2, ⟨compared.scan.frame.memory, compared.scan.frame.stack,
      compared.scan.frame.lookupReg, compared.scan.frame.nodeReg, compared.scan.frame.countReg⟩,
      compared.scan.indexReg⟩⟩
  · have falseBit : nearerAt initial i = false := Bool.eq_false_iff.mpr closer
    let t31 := s.setPC (sitePC initial.pc 31)
    let t32 := writeAt t31 21 (t31.readReg64 (.gpr 21) + 1#64) (sitePC initial.pc 32)
    have fall := compared.scan.cursor.cbnz (j := 31) entry 12 false rfl (pick.trans falseBit) rfl
    have c31 : Cursor initial 31 t31 := fall.2
    have increment := c31.add (j := 32) entry 21 21 1 (by decide) rfl rfl
    have c32 : Cursor initial 32 t32 := increment.2
    have back := c32.jump (j := 22) entry (-40#64) rfl rfl
    simp only [finishProbeTrace, probeNext, probeIndex, falseBit, Bool.false_eq_true, if_false]
    refine ⟨_, fall.1.append (increment.1.append back.1), ⟨back.2, ?_, ?_⟩⟩
    · refine ⟨?_, compared.scan.frame.stack, ?_, ?_, ?_⟩
      · exact compared.scan.frame.memory
      · exact (Discv5.Model.NodeCount.ARM64.write_other t31 21 19 _ _ (by decide)).trans compared.scan.frame.lookupReg
      · exact (Discv5.Model.NodeCount.ARM64.write_other t31 21 20 _ _ (by decide)).trans compared.scan.frame.nodeReg
      · exact (Discv5.Model.NodeCount.ARM64.write_other t31 21 22 _ _ (by decide)).trans compared.scan.frame.countReg
    · change t32.readReg64 (.gpr 21) = _
      rw [show t32.readReg64 (.gpr 21) = t31.readReg64 (.gpr 21) + 1#64 from write_same t31 21 _ _ (by decide)]
      change s.readReg64 (.gpr 21) + 1#64 = _
      rw [compared.scan.indexReg]
      exact (BitVec.ofNat_add ..).symm

def remainingPosition (initial : State) (index count : Nat) : Nat :=
  index + ((List.range' index count).takeWhile (fun i => !nearerAt initial i)).length

def orderTestTrace (initial : State) : List Access := [event initial.pc 22, event initial.pc 23]

def orderRoundTrace (initial : State) (index : Nat) : List Access :=
  orderTestTrace initial ++ (prepareCloserTrace initial ++ (canonicalCloserTrace initial index ++ finishProbeTrace initial index))

def canonicalOrderTrace (initial : State) : Nat → Nat → List Access
  | _, 0 => orderTestTrace initial
  | i, fuel+1 => orderRoundTrace initial i ++
      if nearerAt initial i then [] else canonicalOrderTrace initial (i+1) fuel

theorem scan_order {initial pre before s : State} {i fuel : Nat}
    (callee : Discv5.Requirements.Closer.ARM64.Expected) (entry : Entry initial)
    (found : FindReturned initial pre before) (start : OrderCursor initial before 22 i s)
    (remaining : i + fuel = count initial) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      OrderCursor initial before 33 (remainingPosition initial i fuel) t ∧
      trace.length ≤ 62*fuel+2 ∧ trace = canonicalOrderTrace initial i fuel := by
  induction fuel generalizing i s with
  | zero =>
    obtain ⟨t, native, ready⟩ := order_guard entry start (by omega)
    have exhausted : ¬i < count initial := by omega
    rw [orderNext, if_neg exhausted] at ready
    exact ⟨t, _, native, by simpa [remainingPosition, List.range'] using ready, Nat.le_refl _, rfl⟩
  | succ fuel ih =>
    have listed : i < count initial := by omega
    have whole := entry.countLimit
    have slotInside : i < capacity := by omega
    obtain ⟨_, guard, afterGuard⟩ := order_guard entry start (by omega)
    rw [orderNext, if_pos listed] at afterGuard
    obtain ⟨_, prepare, ready⟩ := prepare_closer entry afterGuard
    obtain ⟨_, call, value⟩ := call_closer callee entry found ready slotInside
    obtain ⟨t, step, continued⟩ := finish_probe entry value
    rw [closer_trace_fixed entry found ready slotInside] at call
    have head : Replay initial.pc (returnPC initial) s (orderRoundTrace initial i) t :=
      guard.append (prepare.append (call.append step))
    have called : (canonicalCloserTrace initial i).length ≤ 52 := by
      simp only [canonicalCloserTrace, List.length_cons, List.length_map]
      have bound := Discv5.Model.Closer.ARM64.callTrace_bound (closerAddress initial.pc)
        (node initial) (slot initial i) (lookup initial) initial.mem
      omega
    have probe : (finishProbeTrace initial i).length ≤ 3 := by
      unfold finishProbeTrace
      split <;> simp
    have length : (orderRoundTrace initial i).length ≤ 62 := by
      simp only [orderRoundTrace, List.length_append]
      change 2 + (5 + ((canonicalCloserTrace initial i).length + (finishProbeTrace initial i).length)) ≤ 62
      omega
    cases decision : nearerAt initial i with
    | true =>
      simp only [probeNext, probeIndex, decision, if_true] at continued
      refine ⟨t, _, head, by simpa [remainingPosition, List.range'_succ, List.takeWhile, decision] using continued,
        Nat.le_trans length (by omega), ?_⟩
      simp [canonicalOrderTrace, decision]
    | false =>
      simp only [probeNext, probeIndex, decision, Bool.false_eq_true, if_false] at continued
      obtain ⟨final, _, tail, endState, tailBound, tailShape⟩ := ih continued (by omega)
      have index : remainingPosition initial i (fuel + 1) = remainingPosition initial (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, decision]
        omega
      refine ⟨final, _, head.append tail, index.symm ▸ endState, ?_, ?_⟩
      · rw [List.length_append]
        omega
      · simp [canonicalOrderTrace, decision, tailShape]

end Discv5.CandidateInsert.ARM64
