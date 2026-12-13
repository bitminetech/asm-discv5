import Proofs.Discv5ShellReceiveX86_64WindowsScheduleTotal

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary WindowsWait
open Discv5.ShellNow.X86_64.Windows (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem Replay.atClockEffect {g api table deadline owner socket s out old final trace effects}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket s old trace effects out final)
    (returned : out.rip = resume owner) (atClock : s.rip = clockPC owner.rip) :
    ∃ completion tail, effects = .clock completion :: tail := by
  have region := (child_start owner).1
  cases run with
  | done => exact False.elim (child_not_return entry region (atClock.symm.trans returned))
  | instruction site _ _ _ loc =>
    exact False.elim (instruction_child site owner.rip (off := 0x340) (by decide) (loc.symm.trans atClock))
  | clock c => exact ⟨c, _, rfl⟩
  | endpoint atEndpoint => exact False.elim (clock_not_endpoint _ (atClock.symm.trans atEndpoint))
  | poll _ _ _ atAPI => exact False.elim (child_not_api entry region (by rw [← atClock, atAPI]; simp))
  | receive _ _ _ atAPI => exact False.elim (child_not_api entry region (by rw [← atClock, atAPI]; simp))
  | lastError _ _ _ _ atAPI => exact False.elim (child_not_api entry region (by rw [← atClock, atAPI]; simp))

theorem Replay.atNativeEffect {g api table deadline owner socket s out old final trace effects a}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket s old trace effects out final)
    (returned : out.rip = resume owner) (atAPI : s.rip = a)
    (binding : a ∈ [api.clock, api.poll, api.receive, api.error]) :
    (∃ args c regs tail, a = api.poll ∧ old = none ∧ effects = .poll args c regs :: tail) ∨
    (∃ args c regs tail, a = api.receive ∧ old = none ∧ effects = .receive args c regs :: tail ∧
      receiveSenderValid s c) ∨
    (∃ e regs tail, a = api.error ∧ old = some e ∧ effects = .lastError e regs :: tail) := by
  cases run with
  | done => exact False.elim ((entry.apiApart a binding).1 (atAPI.symm.trans returned))
  | instruction site _ _ _ loc =>
    exact False.elim (instruction_api entry site (by rw [← loc, atAPI]; exact binding))
  | clock _ atClock =>
    exact False.elim (child_not_api entry (child_start owner).1 (by rw [← atClock, atAPI]; exact binding))
  | endpoint atEndpoint =>
    exact False.elim (child_not_api entry (child_start owner).2 (by rw [← atEndpoint, atAPI]; exact binding))
  | poll regs c _ loc _ _ _ _ =>
    exact .inl ⟨_, c, regs, _, atAPI.symm.trans loc, rfl, rfl⟩
  | receive regs c _ loc _ _ _ _ sender =>
    exact .inr (.inl ⟨_, c, regs, _, atAPI.symm.trans loc, rfl, rfl, sender⟩)
  | lastError regs e _ _ loc =>
    exact .inr (.inr ⟨e, regs, _, atAPI.symm.trans loc, rfl, rfl⟩)

theorem distinct_native {g api table deadline owner socket}
    (entry : Entry g api table socket deadline owner) :
    api.poll ≠ api.receive ∧ api.poll ≠ api.error ∧ api.receive ≠ api.error := by
  have h := entry.apiDistinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨fun eq => h.2.1 (.inl eq), fun eq => h.2.1 (.inr eq), h.2.2.1⟩

private theorem accept_prefix {g api table owner socket deadline out trace actual} {schedule : Schedule socket}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual)
    (valid : schedule.Valid (g := g) (api := api) (owner := owner))
    {rest} (inputs : actual.map Effect.input = schedule.inputs deadline ++ rest) :
    schedule.Accepts deadline actual := by
  obtain ⟨_, actualRun, returned⟩ := done
  obtain ⟨_, ⟨_, _, _, expectedRun, _, _, _, expectedReturned, _⟩, accepted⟩ :=
    schedule.refines entry valid
  unfold Schedule.Accepts at accepted
  obtain ⟨_, _, _, effectSplit, _, tail⟩ :=
    expectedRun.extend entry actualRun (inputs.trans (by rw [accepted])) returned
  obtain ⟨_, _, empty, _⟩ := tail.returned_only entry expectedReturned.1
  unfold Schedule.Accepts
  rwa [effectSplit, empty, List.append_nil]

private theorem before_effect {g api table owner socket deadline out trace actual probe result pre next rest}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual)
    (refined : Refines g api owner socket deadline result probe)
    (split : probe = pre ++ next :: rest)
    {inputTail} (inputs : actual.map Effect.input = pre.map Effect.input ++ inputTail) :
    ∃ call suffix remaining pending final, call.rip = next.site api owner.rip ∧
      next.BeforeError pending ∧ remaining.map Effect.input = inputTail ∧
      Replay g api owner socket call pending suffix remaining out final := by
  obtain ⟨_, _, _, exampleRun, _, _⟩ := refined
  obtain ⟨call, _, pending, prefixRun, site, error⟩ := exampleRun.cutEffect split
  obtain ⟨final, actualRun, returned⟩ := done
  obtain ⟨suffix, remaining, _, _, mapEq, tail⟩ :=
    prefixRun.extend entry actualRun inputs returned
  exact ⟨call, suffix, remaining, pending, final, site, error, mapEq, tail⟩

private theorem take_error {g api table owner socket deadline out trace actual probe result pre errno regs rest}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual)
    (refined : Refines g api owner socket deadline result probe)
    (split : probe = pre ++ Effect.lastError errno regs :: rest)
    {inputTail} (inputs : actual.map Effect.input = pre.map Effect.input ++ inputTail) :
    ∃ actualRegs other, inputTail = Input.lastError errno actualRegs :: other := by
  obtain ⟨call, _, remaining, pending, _, site, error, mapEq, tail⟩ :=
    before_effect entry done refined split inputs
  change call.rip = api.error at site
  change pending = some errno at error
  obtain ⟨_, _, returned⟩ := done
  rcases tail.atNativeEffect entry returned site (by simp) with p | r | e
  · obtain ⟨_, _, _, _, eq, _⟩ := p
    exact False.elim ((distinct_native entry).2.1 eq.symm)
  · obtain ⟨_, _, _, _, eq, _⟩ := r
    exact False.elim ((distinct_native entry).2.2 eq.symm)
  · obtain ⟨actualErrno, actualRegs, _, _, actualError, rfl⟩ := e
    cases Option.some.inj (error.symm.trans actualError)
    exact ⟨actualRegs, _, mapEq.symm⟩

private theorem take_first {g api table owner socket deadline out trace actual}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual) :
    ∃ first rest, actual.map Effect.input = Input.clock first :: rest := by
  obtain ⟨_, actualRun, returned⟩ := done
  obtain ⟨prologue, live, pc, rsp, _, _, _, stable, _⟩ := reaches_first_clock_call entry
  obtain ⟨call, _, childPC, _, _, _, _⟩ := first_clock_call_replay entry stable live pc rsp
  have before := prologue.append call
  obtain ⟨_, _, _, same, _, tail⟩ :=
    before.extend entry actualRun (rest := actual.map Effect.input) rfl returned
  obtain ⟨first, _, effects⟩ := tail.atClockEffect entry returned childPC
  rw [same, effects]
  exact ⟨first, _, rfl⟩

private theorem take_poll {g api table owner socket deadline out trace actual first rest}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual)
    (inputs : actual.map Effect.input = Input.clock first :: rest) :
    ∃ completion regs other, rest = Input.poll completion regs :: other := by
  obtain ⟨_, actualRun, returned⟩ := done
  obtain ⟨_, _, front, _, pending⟩ := pending_poll entry first
  obtain ⟨_, _, _, _, mapEq, tail⟩ := front.extend entry actualRun inputs returned
  rcases tail.atNativeEffect entry returned pending.2.1 (by simp) with p | r | e
  · obtain ⟨_, completion, regs, _, _, _, rfl⟩ := p
    exact ⟨completion, regs, _, mapEq.symm⟩
  · obtain ⟨_, _, _, _, eq, _⟩ := r
    exact False.elim ((distinct_native entry).1 eq)
  · obtain ⟨_, _, _, eq, _⟩ := e
    exact False.elim ((distinct_native entry).2.1 eq)

private theorem take_receive {g api table owner socket deadline out trace actual first pollRegs flags positive rest}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual)
    (inputs : actual.map Effect.input = Input.clock first :: Input.poll (.signaled flags positive) pollRegs :: rest) :
    ∃ completion regs other, rest = Input.receive completion regs :: other ∧
      (∀ call pre poll, Replay g api owner socket owner none pre
        [.clock first, .poll poll (.signaled flags positive) pollRegs] call none →
        call.rip = api.receive → receiveSenderValid call completion) := by
  obtain ⟨_, _, ⟨pre, front, atReceive⟩, _⟩ :=
    refines_receive_success entry first pollRegs flags positive
  obtain ⟨_, actualRun, returned⟩ := done
  obtain ⟨_, _, _, _, mapEq, tail⟩ := front.extend entry actualRun inputs returned
  rcases tail.atNativeEffect entry returned atReceive (by simp) with p | r | e
  · obtain ⟨_, _, _, _, eq, _⟩ := p
    exact False.elim ((distinct_native entry).1 eq.symm)
  · obtain ⟨_, c, regs, _, _, _, rfl, _⟩ := r
    refine ⟨c, regs, _, mapEq.symm, ?_⟩
    intro call pre poll before whereAt
    have received := inputs.trans (congrArg (List.cons (Input.clock first))
      (congrArg (List.cons (Input.poll (.signaled flags positive) pollRegs)) mapEq.symm))
    obtain ⟨_, _, _, _, remaining, suffix⟩ := before.extend entry actualRun received returned
    rcases suffix.atNativeEffect entry returned whereAt (by simp) with p | r | e
    · obtain ⟨_, _, _, _, eq, _⟩ := p
      exact False.elim ((distinct_native entry).1 eq.symm)
    · obtain ⟨_, _, _, _, _, _, rfl, sender⟩ := r
      simp only [List.map_cons, List.cons.injEq, Effect.input, Input.receive.injEq] at remaining
      obtain ⟨⟨rfl, _⟩, _⟩ := remaining
      exact sender
    · obtain ⟨_, _, _, eq, _⟩ := e
      exact False.elim ((distinct_native entry).2.2 eq)
  · obtain ⟨_, _, _, eq, _⟩ := e
    exact False.elim ((distinct_native entry).2.2 eq)

/-- Every native return determines one reference schedule, including the actual
diagnostic read following a failed poll or receive. -/
theorem Replay.scheduleTotal {g api table owner socket deadline out trace actual}
    (entry : Entry g api table socket deadline owner)
    (done : Finished (g := g) (api := api) (owner := owner) (socket := socket) out trace actual) :
    ∃ schedule : Schedule socket, schedule.Accepts deadline actual := by
  obtain ⟨first, _, atFirst⟩ := take_first entry done
  obtain ⟨poll, pollRegs, rest, rfl⟩ := take_poll entry done atFirst
  cases poll with
  | timedOut =>
    by_cases due : firstInterval deadline first = 0
    · refine ⟨.timeout first pollRegs first, accept_prefix entry done trivial (rest := rest) ?_⟩
      simpa [Schedule.inputs, due] using atFirst
    · obtain ⟨poll, refined⟩ := refines_timeout entry first pollRegs first
      obtain ⟨_, _, _, _, _, site, _, mapEq, suffix⟩ := before_effect entry done refined
        (pre := [.clock first, .poll poll .timedOut pollRegs])
        (next := .clock first) (rest := []) (by simp [due]) atFirst
      have actualDone := done
      obtain ⟨_, _, returned⟩ := actualDone
      obtain ⟨confirm, other, rfl⟩ := suffix.atClockEffect entry returned site
      refine ⟨.timeout first pollRegs confirm,
        accept_prefix entry done trivial (rest := other.map Effect.input) ?_⟩
      rw [← mapEq] at atFirst
      exact (by simpa [Schedule.inputs, due, Effect.input] using atFirst)
  | failed errno valid flags =>
    obtain ⟨poll, refined⟩ := refines_poll_error entry first pollRegs first errno valid flags
    obtain ⟨actualRegs, other, rfl⟩ := take_error entry done refined
      (pre := [.clock first, .poll poll (.failed errno valid flags) pollRegs]) rfl atFirst
    exact ⟨.pollError first pollRegs actualRegs errno valid flags,
      accept_prefix entry done trivial (rest := other) atFirst⟩
  | signaled flags positive =>
    obtain ⟨c, recvRegs, other, rfl, sender⟩ := take_receive entry done atFirst
    cases reply : c.reply with
    | transferred datagram =>
      exact ⟨.receiveSuccess first pollRegs recvRegs flags positive c datagram reply,
        accept_prefix entry done sender (rest := other) atFirst⟩
    | oversized datagram =>
      have failure : c.lastError = some 10040 := by simp [ReceiveCompletion.lastError, reply]
      obtain ⟨poll, recv, refined⟩ := refines_receive_error entry first pollRegs recvRegs first flags positive c failure
      obtain ⟨actualRegs, extra, rfl⟩ := take_error entry done refined
        (pre := [.clock first, .poll poll (.signaled flags positive) pollRegs, .receive recv c recvRegs])
        rfl atFirst
      exact ⟨.receiveError first pollRegs recvRegs actualRegs flags positive c 10040 failure,
        accept_prefix entry done trivial (rest := extra) atFirst⟩
    | failed errno patches =>
      have failure : c.lastError = some errno := by simp [ReceiveCompletion.lastError, reply]
      obtain ⟨poll, recv, refined⟩ := refines_receive_error entry first pollRegs recvRegs first flags positive c failure
      obtain ⟨actualRegs, extra, rfl⟩ := take_error entry done refined
        (pre := [.clock first, .poll poll (.signaled flags positive) pollRegs, .receive recv c recvRegs])
        rfl atFirst
      exact ⟨.receiveError first pollRegs recvRegs actualRegs flags positive c errno failure,
        accept_prefix entry done trivial (rest := extra) atFirst⟩

end Discv5.ShellReceive.X86_64.Windows
