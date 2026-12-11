import Proofs.Discv5ShellSendRISCV64LinuxFunctional

namespace Discv5.ShellSend.RISCV64.Linux

open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

theorem Mirrored.replay {place : Placement} {completion : Completion} {initial : Machine}
    {action : Action} {s final : Machine} {trace : List Observation} {effects : List Effect}
    (mirror : Mirrored place completion initial action s trace effects final) :
    Replay place completion (pc initial) (link initial) s trace effects final := by
  induction mirror with
  | done s => exact .done s
  | next one _ _ ih => exact one.append ih

theorem Mirrored.patched {place : Placement} {completion : Completion} {initial : Machine}
    {action : Action} {s final : Machine} {trace : List Observation} {effects : List Effect}
    (mirror : Mirrored place completion initial action s trace effects final)
    (a : Address) (b : BitVec 8) (peer : Peer place initial action a) :
    Replay place completion (pc initial) (link initial) (patch s a b) trace effects (patch final a b) := by
  induction mirror with
  | done s => exact .done _
  | next _ patchOne _ ih => exact (patchOne a b peer).append ih

theorem Mirrored.cut {place : Placement} {completion : Completion} {initial : Machine}
    {action : Action} {s final : Machine} {trace : List Observation} {effects : List Effect}
    (mirror : Mirrored place completion initial action s trace effects final)
    (count : Nat) (fits : count ≤ trace.length) :
    ∃ middle before after first last, count = before.length ∧ trace = before ++ after ∧
      effects = first ++ last ∧ Mirrored place completion initial action s before first middle ∧
      Mirrored place completion initial action middle after last final := by
  induction mirror generalizing count with
  | done state =>
    have zero : count = 0 := by simpa using fits
    exact ⟨state, [], [], [], [], zero, rfl, rfl, .done _, .done _⟩
  | @next state next final tail emitted remaining observation head patchHead later ih =>
    cases count with
    | zero => exact ⟨state, [], observation :: tail, [], emitted ++ remaining, rfl, rfl, rfl,
        .done _, .next head patchHead later⟩
    | succ count =>
      obtain ⟨middle, before, after, first, last, countEq, traceEq, effectsEq, pre, post⟩ :=
        ih count (Nat.le_of_succ_le_succ fits)
      exact ⟨middle, observation :: before, after, emitted ++ first, last,
        congrArg Nat.succ countEq, congrArg (List.cons observation) traceEq,
        by rw [effectsEq, List.append_assoc], .next head patchHead pre, post⟩

theorem patchCut {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {completion : Completion} {initial middle final : Machine}
    {before after : List Observation} {first last : List Effect}
    (entry : Entry place table socket action initial)
    (environment : EnvironmentReady socket action completion)
    (preRun : Replay place completion (pc initial) (link initial) initial before first middle)
    (suffix : Replay place completion (pc initial) (link initial) middle after last final)
    (returned : final.regs.get? .PC = some (link initial))
    (a : Address) (b : BitVec 8) (peer : Peer place initial action a) :
    Replay place completion (pc initial) (link initial) (patch initial a b) before first (patch middle a b) ∧
    Replay place completion (pc initial) (link initial) (patch middle a b) after last (patch final a b) := by
  obtain ⟨_, exact⟩ := exactVerified entry environment ⟨preRun.append suffix, returned⟩
  obtain ⟨mid, seen, future, emitted, pending, count, trace, effects, pre, post⟩ :=
    exact.mirrored.cut before.length (by simp [List.length_append])
  obtain ⟨sameMid, sameTrace, sameEffect⟩ := preRun.sameLength pre.replay count.symm
  subst mid
  subst seen
  subst emitted
  have afterEq := List.append_cancel_left trace
  have lastEq := List.append_cancel_left effects
  exact ⟨pre.patched a b peer, afterEq.symm ▸ lastEq.symm ▸ post.patched a b peer⟩

end Discv5.ShellSend.RISCV64.Linux
