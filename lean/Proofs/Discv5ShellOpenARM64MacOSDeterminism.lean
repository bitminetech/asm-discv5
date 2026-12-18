import Proofs.Discv5ShellOpenARM64MacOSSites

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS

theorem Replay.extend {owner : State} {s t u : State} {c : Environment}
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
    | native _ pc => exact (slot_not_stub (fetched.2.1.symm.trans pc)).elim
  | native op pc live route entry tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' => exact (slot_not_stub (fetched'.2.1.symm.trans pc)).elim
    | sockaddr atPC => exact (stub_not_sockaddr (pc.symm.trans atPC)).elim
    | endpoint atPC => exact (stub_not_endpoint (pc.symm.trans atPC)).elim
    | native op' pc' _ route' _ tail' =>
      obtain rfl := stub_unique (pc.symm.trans pc')
      obtain ⟨rfl, rfl⟩ := route.unique route'
      obtain ⟨suffix, remaining, eq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [eq, List.append_assoc]; rfl, by rw [tailEq]; rfl, replay⟩
  | sockaddr atPC live link stack checked source target child tail ih =>
    cases right with
    | done => exact (live returned).elim
    | ordinary _ _ fetched' => exact (slot_not_sockaddr (fetched'.2.1.symm.trans atPC)).elim
    | native _ pc => exact (stub_not_sockaddr (pc.symm.trans atPC)).elim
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
    | native _ pc => exact (stub_not_endpoint (pc.symm.trans atPC)).elim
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
  | native _ _ live => exact (live returned).elim

theorem Finished.unique {s t u : State} {trace other : List Observation} {effects actual : List Receipt}
    {c : Environment} (first : Finished s c t trace effects) (second : Finished s c u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨suffix, rest, otherEq, effectsEq, run⟩ := first.1.extend second.1 second.2
  obtain ⟨same, rfl, rfl⟩ := run.returned_only first.2
  exact ⟨same, otherEq.trans (List.append_nil _), effectsEq.trans (List.append_nil _)⟩


end Discv5.ShellOpen.ARM64.MacOS
