import Proofs.Discv5ShellReceiveARM64LinuxExecute

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private def byteOffset (i : Slot) : Address := BitVec.ofNat 64 (i.val * 4)

private theorem offset_unique : ∀ i j : Slot, byteOffset i = byteOffset j → i = j := by decide +kernel

theorem pc_unique (base : Address) {i j : Slot} (same : pcAt base i = pcAt base j) : i = j :=
  offset_unique i j ((BitVec.add_right_inj base).mp same)

private theorem slot_before_clock : ∀ i : Slot, byteOffset i ≠ -(704#64) := by decide +kernel
private theorem before_endpoint : ∀ i : Slot, byteOffset i ≠ -(848#64) := by decide +kernel

theorem slot_not_clock {base : Address} {i : Slot} : pcAt base i ≠ clockBase base := by
  intro same
  rw [clockBase, BitVec.sub_eq_add_neg] at same
  exact slot_before_clock i ((BitVec.add_right_inj base).mp same)

theorem slot_not_endpoint {base : Address} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro same
  rw [endpointBase, BitVec.sub_eq_add_neg] at same
  exact before_endpoint i ((BitVec.add_right_inj base).mp same)

theorem clock_not_endpoint {base : Address} : clockBase base ≠ endpointBase base := by
  intro same
  rw [clockBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at same
  exact (by decide +kernel : -(704#64) ≠ -(848#64)) ((BitVec.add_right_inj base).mp same)

private theorem user_not_trap {base : Address} {s : State} {i j : Slot} {instr : Instr}
    (user : Fetches base s i instr) (ordinary : instr ≠ .system false 0)
    (trap : Fetches base s j (.system false 0)) : False :=
  ordinary (Option.some.inj (user.2.2.2.symm.trans trap.2.2.2))

private theorem poll_not_receive {base : Address} {s : State}
    (polling : Fetches base s pollSlot (.system false 0))
    (receiving : Fetches base s receiveSlot (.system false 0)) : False :=
  (by decide : pollSlot ≠ receiveSlot) (pc_unique base (polling.2.1.symm.trans receiving.2.1))

theorem Replay.extend {owner : State} {s t u : State}
    {trace other : List Observation} {effects rest actual : List Effect}
    (left : Replay owner s trace effects t) (right : Replay owner s other actual u)
    (receipts : actual.map Effect.receipt = effects.map Effect.receipt ++ rest.map Effect.receipt)
    (returned : u.pc = continuation owner) :
    ∃ suffix remaining, other = trace ++ suffix ∧ actual = effects ++ remaining ∧
      remaining.map Effect.receipt = rest.map Effect.receipt ∧ Replay owner t suffix remaining u := by
  induction left generalizing u other actual with
  | done =>
    exact ⟨other, actual, rfl, rfl, receipts, right⟩
  | ordinary i instr fetched live ordinary loan step tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary j instr' fetched' _ _ _ step' tail' =>
      have idx := pc_unique owner.pc (fetched.2.1.symm.trans fetched'.2.1)
      subst j
      have same := Option.some.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)
      subst instr'
      rw [step] at step'
      obtain rfl := step'
      obtain ⟨suffix, remaining, traceEq, tailEq, suffixReceipts, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, tailEq, suffixReceipts, replay⟩
    | clock _ atPC => exact (slot_not_clock (fetched.2.1.symm.trans atPC)).elim
    | endpoint atPC => exact (slot_not_endpoint (fetched.2.1.symm.trans atPC)).elim
    | poll _ fetched' => exact (user_not_trap fetched ordinary fetched').elim
    | receive _ fetched' => exact (user_not_trap fetched ordinary fetched').elim
  | clock c atPC live link stack checked child tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' => exact (slot_not_clock (fetched'.2.1.symm.trans atPC)).elim
    | endpoint atPC' => exact (clock_not_endpoint (atPC.symm.trans atPC')).elim
    | poll _ fetched' => exact (slot_not_clock (fetched'.2.1.symm.trans atPC)).elim
    | receive _ fetched' => exact (slot_not_clock (fetched'.2.1.symm.trans atPC)).elim
    | clock c' atPC' live' link' stack' checked' child' tail' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.receipt] at receipts
      obtain ⟨head, restEQ⟩ := receipts
      obtain rfl := Receipt.clock.inj head
      obtain ⟨stateEQ, traceEQ⟩ := child.unique child'
      rw [← stateEQ] at tail'
      obtain ⟨suffix, remaining, otherEQ, tailEq, suffixReceipts, replay⟩ := ih tail' restEQ returned
      exact ⟨suffix, remaining, by rw [← traceEQ, otherEQ, List.append_assoc],
        by rw [tailEq]; rfl, suffixReceipts, replay⟩
  | endpoint atPC live link stack checked source target child tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' => exact (slot_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | clock _ atPC' => exact (clock_not_endpoint (atPC'.symm.trans atPC)).elim
    | poll _ fetched' => exact (slot_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | receive _ fetched' => exact (slot_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | endpoint atPC' live' link' stack' checked' source' target' child' tail' =>
      obtain ⟨stateEQ, traceEQ⟩ := child.unique child'
      rw [← stateEQ] at tail'
      obtain ⟨suffix, remaining, otherEQ, tailEq, suffixReceipts, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [← traceEQ, otherEQ, List.append_assoc],
        tailEq, suffixReceipts, replay⟩
  | poll c fetched live number loan tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' _ ordinary => exact (user_not_trap fetched' ordinary fetched).elim
    | clock _ atPC => exact (slot_not_clock (fetched.2.1.symm.trans atPC)).elim
    | endpoint atPC => exact (slot_not_endpoint (fetched.2.1.symm.trans atPC)).elim
    | receive _ fetched' => exact (poll_not_receive fetched fetched').elim
    | poll c' fetched' live' number' loan' tail' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.receipt] at receipts
      obtain ⟨head, restEQ⟩ := receipts
      obtain rfl := Receipt.poll.inj head
      obtain ⟨suffix, remaining, eq, tailEq, suffixReceipts, replay⟩ := ih tail' restEQ returned
      exact ⟨suffix, remaining, by rw [eq]; rfl, by rw [tailEq]; rfl, suffixReceipts, replay⟩
  | receive c fetched live number loan tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' _ ordinary => exact (user_not_trap fetched' ordinary fetched).elim
    | clock _ atPC => exact (slot_not_clock (fetched.2.1.symm.trans atPC)).elim
    | endpoint atPC => exact (slot_not_endpoint (fetched.2.1.symm.trans atPC)).elim
    | poll _ fetched' => exact (poll_not_receive fetched' fetched).elim
    | receive c' fetched' live' number' loan' tail' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.receipt] at receipts
      obtain ⟨head, restEQ⟩ := receipts
      obtain rfl := Receipt.receive.inj head
      obtain ⟨suffix, remaining, eq, tailEq, suffixReceipts, replay⟩ := ih tail' restEQ returned
      exact ⟨suffix, remaining, by rw [eq]; rfl, by rw [tailEq]; rfl, suffixReceipts, replay⟩

theorem Replay.returned_only {owner s t : State} {trace effects}
    (run : Replay owner s trace effects t) (returned : s.pc = continuation owner) :
    t = s ∧ trace = [] ∧ effects = [] := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ _ _ live => exact (live returned).elim
  | clock _ _ live => exact (live returned).elim
  | endpoint _ live => exact (live returned).elim
  | poll _ _ live => exact (live returned).elim
  | receive _ _ live => exact (live returned).elim

theorem Finished.unique {s t u : State} {trace other : List Observation} {effects actual : List Effect}
    (first : Finished s t trace effects) (second : Finished s u other actual)
    (receipts : actual.map Effect.receipt = effects.map Effect.receipt) :
    u = t ∧ other = trace ∧ actual = effects := by
  have joined : actual.map Effect.receipt = effects.map Effect.receipt ++ [].map Effect.receipt := by
    simpa only [List.map_nil, List.append_nil] using receipts
  obtain ⟨suffix, rest, otherEq, effectsEq, _, run⟩ := first.1.extend second.1 joined second.2
  obtain ⟨same, rfl, rfl⟩ := run.returned_only first.2
  exact ⟨same, otherEq.trans (List.append_nil _), effectsEq.trans (List.append_nil _)⟩


end Discv5.ShellReceive.ARM64.Linux
