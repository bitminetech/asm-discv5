import ImportedProofs.Secp256k1LiftX.RISCV64.Cost

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (run)

def representedInput (s : CPU) : Option ProjectivePoint :=
  (liftX (tagInput s).toNat (coordinateInput s).value).map montgomeryPoint

structure SerialResult (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  restored : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : t.reg 10 = if (representedInput s).isSome then 0#64 else 5#64
  validPoint : ∀ point, representedInput s = some point → outputPoint s t = point
  frame : ∀ p, ¬(stackAt s).Contains p → ¬(outputAt s).Contains p → t.mem.cells p = s.mem.cells p

  rejectedFrame : representedInput s = none → ∀ p, ¬(stackAt s).Contains p →
    ¬(FieldSlot.x.region s).Contains p → t.mem.read8 p = s.mem.read8 p
  invalidFrame : ¬(recognizedTag (tagInput s) ∧ (coordinateInput s).value < prime) →
    ∀ p, ¬(stackAt s).Contains p → t.mem.read8 p = s.mem.read8 p

theorem read8_of_cells {a b : Arm64.Memory} {p : Addr} (cells : a.cells p = b.cells p) :
    a.read8 p = b.read8 p := by
  unfold Arm64.Memory.read8
  rw [cells]

theorem recognized_nat (a : BitVec 8) : recognizedTag a ↔ a.toNat = 2 ∨ a.toNat = 3 := by
  unfold recognizedTag
  bv_omega

theorem rejected_result {s t : CPU} (c : EntryResources s) (rejected : Rejected s t)
    (none : representedInput s = none) : SerialResult s t := by
  have outside (p : Addr) (away : ¬(stackAt s).Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [rejected.memory]
    exact (enter_effect s).outside p (c.outside_save p away)
  refine ⟨rejected.pc, rejected.stack, rejected.registers, ?_, ?_, ?_, ?_, ?_⟩
  · rw [none]; exact rejected.result
  · simp [none]
  · exact fun p away _ => outside p away
  · exact fun _ p away _ => read8_of_cells (outside p away)
  · exact fun _ p away => read8_of_cells (outside p away)

theorem serial_success_result {s before after : CPU} {events : List (List Access)}
    (ret : Returned s before after) (state : WorkingState s before events true) (ok : before.reg 10 = 0#64)
    (point : ProjectivePoint) (published : outputPoint s before = point)
    (answer : representedInput s = some point)
    (encoded : recognizedTag (tagInput s) ∧ (coordinateInput s).value < prime) : SerialResult s after := by
  refine ⟨ret.pc, ret.stack, ret.restored, ?_, ?_, ?_, ?_, ?_⟩
  · rw [answer, ret.result, ok]
    rfl
  · intro chosen h
    have same := Option.some.inj (answer.symm.trans h)
    have memory : outputPoint s after = outputPoint s before := by
      unfold outputPoint
      rw [ret.memory]
    exact memory.trans (published.trans same)
  · intro p st out
    rw [ret.memory]
    exact state.cells p st out

  · intro none
    rw [answer] at none
    contradiction
  · exact fun invalid => (invalid encoded).elim

private theorem serial_answer_values (tag x : Nat) (encoded : (tag = 2 ∨ tag = 3) ∧ x < prime)
    (good : rootCandidate x ^ 2 % prime = rhs x) :
    (liftX tag x).map montgomeryPoint =
      some ⟨encodeMont prime x,
        if rootCandidate x % 2 = tag % 2 then encodeMont prime (rootCandidate x)
        else (prime - encodeMont prime (rootCandidate x)) % prime, 0x1000003d1⟩ := by
  have expected := choose_y tag x encoded ((square_check x).mpr good)
  rw [parity_operand] at expected
  exact expected

theorem serial_answer {s : CPU}
    (encoded : ((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime)
    (good : validRoot s) :
    representedInput s = some ⟨encodeMont prime (coordinateInput s).value, selectedY s, 0x1000003d1⟩ := by
  let x := (coordinateInput s).value
  let tag := (tagInput s).toNat
  let y := rootCandidate x
  let m := encodeMont prime y
  have answer := serial_answer_values tag x encoded good
  show (liftX tag x).map montgomeryPoint = _
  unfold selectedY
  by_cases same : parityMatches s
  · rw [if_pos same]
    have yes : y % 2 = tag % 2 := same
    rw [if_pos yes] at answer
    exact answer
  · rw [if_neg same]
    have no : ¬ y % 2 = tag % 2 := same
    rw [if_neg no] at answer
    exact answer

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8800000 in
private theorem serial_success {s before : CPU} {events : List (List Access)}
    (ready : PublishReady s before events) (c : EntryResources s) (constants : Constants s)
    (encoded : ((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime)
    (good : validRoot s) (bound : events.length ≤ powerSteps + 2586) :
    ∃ trace t, Replay (images s.pc) s trace t ∧ SerialResult s t ∧ trace.length ≤ stepBound := by
  let done := publish ready c constants
  have exit := done.state.exit c done.pc
  exact ⟨_, _, exit.1, serial_success_result exit.2 done.state done.status _ done.result (serial_answer encoded good) ⟨(recognized_nat _).mpr encoded.1, encoded.2⟩, publish_exit_bound before bound⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8800000 in
theorem serial_nonsquare {s candidate : CPU} {resources : PowerResources s (computedRadicand s)}
    (check : CandidateChecked s resources candidate) (c : EntryResources s)
    (encoded : ((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime)
    (good : ¬ validRoot s) :
    ∃ t, Replay (images s.pc) s
      (squareTrace resources candidate ++ Crypto.X25519.Invert.RISCV64.observations leaveCode (passedGate candidate)) t ∧
      SerialResult s t ∧
      (squareTrace resources candidate ++ Crypto.X25519.Invert.RISCV64.observations leaveCode (passedGate candidate)).length ≤ stepBound := by
  have rejectPC : (passedGate candidate).pc = s.pc + BitVec.ofNat 64 0x2a8 := by
    rw [check.pc, if_neg good]
  obtain ⟨replay, ret⟩ := check.state.exit c rejectPC
  have none : representedInput s = none := by
    unfold representedInput
    rw [rejected_candidate _ _ encoded good]
    rfl
  refine ⟨_, replay, ⟨ret.pc, ret.stack, ret.restored, ?_, ?_, ?_, ?_, ?_⟩, square_exit_bound resources candidate⟩
  · rw [none, ret.result]
    exact check.rejectedStatus
  · simp [none]
  · intro p st out
    rw [ret.memory]
    exact check.state.cells p st out
  · intro _ p stack out
    rw [ret.memory]
    exact read8_of_cells (check.state.beforePublication rfl p stack out)
  · exact fun invalid => (invalid ⟨(recognized_nat _).mpr encoded.1, encoded.2⟩).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8800000 in
theorem serial_return (s : CPU) (c : EntryResources s) (constants : Constants s) :
    ∃ trace t, Replay (images s.pc) s trace t ∧ SerialResult s t ∧ trace.length ≤ stepBound := by
  by_cases tag : recognizedTag (tagInput s)
  · by_cases range : (coordinateInput s).value < prime
    · have r := compute_radicand c constants tag range
      obtain ⟨candidate, root⟩ := compute_candidate r c constants
      have check := check_candidate root c constants
      have encoded : ((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime :=
        ⟨(recognized_nat _).mp tag, range⟩
      by_cases good : validRoot s
      · have parity := select_parity check good c constants
        obtain ⟨before, trace, ready, traceShape⟩ := select_sign parity c constants
        have budget : trace.length ≤ powerSteps + 2586 := by
          have sign := sign_bound traceShape.shape
          have localCost := parity_bound (squareTrace (r.power_resources c constants) candidate) (passedGate candidate)
          have earlier := square_bound (r.power_resources c constants) candidate
          omega
        exact serial_success ready c constants encoded good budget
      · obtain ⟨t, ran, result, bound⟩ := serial_nonsquare check c encoded good
        exact ⟨_, t, ran, result, bound⟩
    · have invalid : ¬ (((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime) :=
        fun h => range h.2
      have later : ¬ (Crypto.Kzg.FrFromDigest.digestWords (tagged s).mem ((tagged s).reg 18 + 1#64)).value <
          (Crypto.P256.PointLoad.RISCV64.modulusWordsAt (tagged s)).value := by
        rw [c.tagged_x, c.tagged_modulus, constants.modulus]
        exact range
      obtain ⟨ran, out⟩ := out_of_range_replay s c.ready c.frame c.coordinate c.input_not_saved
        c.linkEven tag later
      have none : representedInput s = none := by
        unfold representedInput
        rw [invalid_encoding _ _ invalid]
        rfl
      exact ⟨_, _, ran, rejected_result c out none, coordinate_exit_bound s⟩
  · obtain ⟨ran, out⟩ := malformed_tag_replay s c.ready c.frame c.input_not_saved c.linkEven tag
    have invalid : ¬ (((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime) :=
      fun h => tag ((recognized_nat _).mpr h.1)
    have none : representedInput s = none := by
      unfold representedInput
      rw [invalid_encoding _ _ invalid]
      rfl
    exact ⟨_, _, ran, rejected_result c out none, bare_exit_bound s⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
