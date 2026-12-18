import Proofs.Discv5ShellOpenARM64LinuxExecute

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux

private def byteOffset (i : Slot) : Address := BitVec.ofNat 64 (i.val * 4)

private theorem offset_unique : ∀ i j : Slot, byteOffset i = byteOffset j → i = j := by decide +kernel

theorem pc_unique (base : Address) {i j : Slot} (same : pcAt base i = pcAt base j) : i = j :=
  offset_unique i j ((BitVec.add_right_inj base).mp same)

private theorem slot_before_sockaddr : ∀ i : Slot, byteOffset i ≠ -(480#64) := by decide +kernel
private theorem before_endpoint : ∀ i : Slot, byteOffset i ≠ -(320#64) := by decide +kernel

theorem slot_not_sockaddr {base : Address} {i : Slot} : pcAt base i ≠ sockaddrBase base := by
  intro same
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at same
  exact slot_before_sockaddr i ((BitVec.add_right_inj base).mp same)

theorem slot_not_endpoint {base : Address} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro same
  rw [endpointBase, BitVec.sub_eq_add_neg] at same
  exact before_endpoint i ((BitVec.add_right_inj base).mp same)

theorem sockaddr_not_endpoint {base : Address} : sockaddrBase base ≠ endpointBase base := by
  intro same
  rw [sockaddrBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at same
  exact (by decide +kernel : -(480#64) ≠ -(320#64)) ((BitVec.add_right_inj base).mp same)

private theorem user_not_trap {base : Address} {s : State} {i j : Slot} {instr : Instr}
    (user : Fetches base s i instr) (ordinary : instr ≠ .system false 0)
    (trap : Fetches base s j (.system false 0)) : False :=
  ordinary (Option.some.inj (user.2.2.2.symm.trans trap.2.2.2))

private theorem trap_unique : ∀ a b : Operation, trapSlot a = trapSlot b → a = b := by
  intro a b
  cases a <;> cases b <;> decide

theorem Replay.extend {owner : State} {s t u : State} {c : Exchange}
    {trace other : List Observation} {effects actual : List Receipt}
    (left : Replay owner c s trace effects t) (right : Replay owner c s other actual u)
    (returned : u.pc = continuation owner) :
    ∃ suffix remaining, other = trace ++ suffix ∧ actual = effects ++ remaining ∧
      Replay owner c t suffix remaining u := by
  induction left generalizing u other actual with
  | done => exact ⟨other, actual, rfl, rfl, right⟩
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
      obtain ⟨suffix, remaining, traceEq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, tailEq, replay⟩
    | sockaddr atPC => exact (slot_not_sockaddr (fetched.2.1.symm.trans atPC)).elim
    | endpoint atPC => exact (slot_not_endpoint (fetched.2.1.symm.trans atPC)).elim
    | trap _ fetched' => exact (user_not_trap fetched ordinary fetched').elim
  | trap op fetched live loan tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' _ ordinary => exact (user_not_trap fetched' ordinary fetched).elim
    | sockaddr atPC => exact (slot_not_sockaddr (fetched.2.1.symm.trans atPC)).elim
    | endpoint atPC => exact (slot_not_endpoint (fetched.2.1.symm.trans atPC)).elim
    | trap op' fetched' _ _ tail' =>
      obtain rfl := trap_unique op op' (pc_unique owner.pc (fetched.2.1.symm.trans fetched'.2.1))
      obtain ⟨suffix, remaining, eq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [eq]; rfl, by rw [tailEq]; rfl, replay⟩
  | sockaddr atPC live link stack checked source target child tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' => exact (slot_not_sockaddr (fetched'.2.1.symm.trans atPC)).elim
    | trap _ fetched' => exact (slot_not_sockaddr (fetched'.2.1.symm.trans atPC)).elim
    | endpoint atPC' => exact (sockaddr_not_endpoint (atPC.symm.trans atPC')).elim
    | sockaddr _ _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEQ, traceEQ⟩ := child.unique child'
      rw [← stateEQ] at tail'
      obtain ⟨suffix, remaining, otherEQ, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [← traceEQ, otherEQ, List.append_assoc], tailEq, replay⟩
  | endpoint atPC live link stack checked source target child tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' => exact (slot_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | trap _ fetched' => exact (slot_not_endpoint (fetched'.2.1.symm.trans atPC)).elim
    | sockaddr atPC' => exact (sockaddr_not_endpoint (atPC'.symm.trans atPC)).elim
    | endpoint _ _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEQ, traceEQ⟩ := child.unique child'
      rw [← stateEQ] at tail'
      obtain ⟨suffix, remaining, otherEQ, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [← traceEQ, otherEQ, List.append_assoc], tailEq, replay⟩

theorem Replay.returned_only {owner s t : State} {trace effects c}
    (run : Replay owner c s trace effects t) (returned : s.pc = continuation owner) :
    t = s ∧ trace = [] ∧ effects = [] := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ _ _ live => exact (live returned).elim
  | sockaddr _ live => exact (live returned).elim
  | endpoint _ live => exact (live returned).elim
  | trap _ _ live => exact (live returned).elim

theorem Finished.unique {s t u : State} {trace other : List Observation} {effects actual : List Receipt}
    {c : Exchange} (first : Finished s c t trace effects) (second : Finished s c u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨suffix, rest, otherEq, effectsEq, run⟩ := first.1.extend second.1 second.2
  obtain ⟨same, rfl, rfl⟩ := run.returned_only first.2
  exact ⟨same, otherEq.trans (List.append_nil _), effectsEq.trans (List.append_nil _)⟩


end Discv5.ShellOpen.ARM64.Linux
