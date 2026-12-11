import Requirements.Discv5ShellSendARM64MacOS

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 7000

private theorem childrenDoNotSend (trace : List Discv5.ShellSockaddr.ARM64.Observation) :
    sentCalls (trace.map Observation.child) = [] := by
  induction trace with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem childrenDoNotQuery (trace : List Discv5.ShellSockaddr.ARM64.Observation) :
    errnoCalls (trace.map Observation.child) = 0 := by
  induction trace with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem Replay.calls {env base stop loader phase s t trace effects final}
    (run : Replay env loader base stop phase s trace effects final t) :
    sentCalls trace = effects.map SendEffect.call := by
  induction run with
  | done => rfl
  | step _ _ _ _ _ _ ih => exact ih
  | loaderStep _ _ _ _ _ _ _ ih => exact ih
  | bind _ _ _ _ _ _ ih => exact ih
  | send _ _ _ _ _ _ _ ih => exact congrArg (List.cons _) ih
  | errno _ _ _ _ _ ih => exact ih
  | child _ _ _ _ ih =>
    simp only [sentCalls, List.filterMap_append]
    rw [show List.filterMap _ _ = [] from childrenDoNotSend _]
    exact ih

private theorem errnoAppend (a b : List Observation) : errnoCalls (a ++ b) = errnoCalls a + errnoCalls b := by
  simp only [errnoCalls, List.filter_append, List.length_append]

private theorem importNoErrno (loader : Loader) (s : State) (name : Import) :
    errnoCalls (importTrace loader s name) = 0 := by
  cases name <;> unfold importTrace <;> split <;> rfl

private theorem expectedQueries (loader : Loader) (s : State) (socket : Socket)
    (act : Action) (c : Completion) :
    errnoCalls (expectedTrace loader s socket act c) =
      match route .macos socket act with
      | .rejected _ => 0
      | .issue _ => match c with | .accepted _ => 0 | .rejected _ => 1 := by
  have setup : errnoCalls (setupTrace s) = 0 := rfl
  have preamble : errnoCalls (preambleTrace s) = 0 := rfl
  have call : errnoCalls (childCallTrace s) = 0 := rfl
  have check : errnoCalls (familyCheckTrace s) = 0 := rfl
  have args : errnoCalls (sendSetupTrace s) = 0 := rfl
  have event : errnoCalls (eventWriteTrace s) = 0 := rfl
  have tail : errnoCalls (epilogueTrace s) = 0 := rfl
  have plain (site : Nat) (read write : Option (Address × Nat)) :
      errnoCalls [.ordinary ⟨sitePC s.pc site, read, write⟩] = 0 := rfl
  have send (target : Address) (call : SendCall) : errnoCalls [.send target call] = 0 := rfl
  have query (target addr : Address) : errnoCalls [.errno target addr] = 1 := rfl
  have tls : errnoCalls [.ordinary ⟨sitePC s.pc 32, some (loader.threadErrno, 4), none⟩,
      .ordinary ⟨sitePC s.pc 33, none, none⟩] = 0 := rfl
  have boundary : errnoCalls (boundaryTrace loader s (canonicalChild s)) = 0 := by
    simp only [boundaryTrace, errnoAppend, setup, preamble, call, check, args, childrenDoNotQuery,
      importNoErrno, plain, Nat.add_zero]
  cases act with
  | other kind => rfl
  | send dest payload =>
    by_cases empty : (sockaddr .macos socket.family dest).length = 0
    · simp [expectedTrace, route, empty, familyRejectedTrace, callerTrace, errnoAppend, setup, preamble,
        call, check, event, tail, childrenDoNotQuery]
    · cases c with
      | accepted => simp only [expectedTrace, route, if_neg empty, acceptedTrace, errnoAppend,
          boundary, send, plain, tail, Nat.add_zero]
      | rejected => simp only [expectedTrace, route, if_neg empty, failedTrace, errnoAppend,
          boundary, send, plain, importNoErrno, query, tls, event, tail, Nat.add_zero, Nat.zero_add]

private theorem delivered {loader entryTable table socket act s t trace effects phase} {env : Environment}
    (entry : Entry loader entryTable socket act s) (ready : env.Ready socket act) (owned : Owns table socket)
    (run : Replay env loader s.pc (continuation s) .idle s trace effects phase t)
    (returned : t.pc = continuation s) : Delivered table socket act trace effects := by
  obtain ⟨event, facts, result, bound, canonical⟩ := returnedCanonical entry ready run returned
  refine ⟨owned, run.calls, event, result, ?_⟩
  rw [canonical, expectedQueries]
  cases routed : route .macos socket act with
  | rejected => rfl
  | issue request =>
    obtain ⟨completion, _, _, _, sent⟩ := issued_result routed result
    cases effects with
    | nil => simp [decodedEffects] at sent
    | cons e tail =>
      cases tail with
      | cons => simp [decodedEffects] at sent
      | nil =>
        simp only [run.effectCompletion e List.mem_cons_self]
        rfl

private theorem runtimeCancelledPublic : CancelledPublic := by
  intro loader peer table peerTable socket other dest target payload bytes s u
    trace alternate timing env otherEnv entry peerEntry same nonempty peerNonempty terminal peerTerminal
  exact cancelledDisclosure entry.base peerEntry.base same nonempty peerNonempty terminal peerTerminal

private theorem returningPublic : ReturningPublic := by
  intro loader peer table peerTable socket other act next s u t v trace alternate effects otherEffects
    env otherEnv entry peerEntry ready peerReady same finish otherFinish
  obtain ⟨_, run, returned⟩ := finish
  obtain ⟨_, peerRun, peerReturned⟩ := otherFinish
  exact (returningDisclosure entry.base peerEntry.base ready peerReady same run peerRun returned peerReturned).1

theorem prove : Equal requirements where
  reference := by
    intro loader table socket act env s t trace effects entry ready finish
    obtain ⟨_, run, returned⟩ := finish
    obtain ⟨event, facts, result, _, _⟩ := returnedCanonical entry.base ready run returned
    exact ⟨event, facts.output, by rw [facts.status]; exact result⟩
  abi := by
    intro loader table socket act env s t trace effects entry ready finish
    obtain ⟨_, run, returned⟩ := finish
    obtain ⟨live, stack, registers, ambient⟩ := returningABI entry.base ready run returned
    exact ⟨live, returned, stack, registers, ambient⟩
  memorySafety := by
    constructor
    · intro loader table socket act env s t trace effects entry ready finish
      obtain ⟨_, run, returned⟩ := finish
      obtain ⟨_, facts, _, _, canonical⟩ := returnedCanonical entry.base ready run returned
      refine ⟨?_, ?_⟩
      · intro e seen
        rw [canonical] at seen
        exact expectedTraceGrant entry.base env.completion e seen
      · refine ⟨?_, facts.frame.2.1⟩
        intro a ordinary errno
        apply facts.frame.1
        rintro (writes | ⟨⟨name, unresolved⟩, _⟩ | writesErrno | ⟨send, _⟩ | ⟨error, _⟩)
        · exact ordinary writes
        · exact Binding.noConfusion ((entry.initialized name).symm.trans unresolved)
        · exact errno writesErrno
        · exact Binding.noConfusion ((entry.initialized .sendto).symm.trans send)
        · exact Binding.noConfusion ((entry.initialized .errno).symm.trans error)
    · exact fun _ _ _ _ _ _ _ _ _ entry terminal => cancellationTraceGrant entry.base terminal
  termination := by
    constructor
    · intro loader table socket act env s entry ready
      obtain ⟨t, trace, sent, event, facts, result, bound, canonical⟩ := returning entry.base env ready
      obtain ⟨phase, run⟩ := facts.replay
      let finish : Finished env loader s t trace sent := ⟨phase, run, facts.pc⟩
      refine ⟨t, trace, sent, finish, bound, ?_, ?_⟩
      · intro u other effects otherFinish
        obtain ⟨_, otherRun, otherReturned⟩ := otherFinish
        obtain ⟨sameState, sameTrace, sameEffects, _⟩ := Replay.unique (distinctPC entry.base) otherRun run otherReturned facts.pc
        exact ⟨sameState, sameTrace, sameEffects⟩
      · exact fun before portion => Nat.le_trans (prefixBound entry.base portion finish) bound
    · intro loader table socket dest payload env s timing entry nonempty
      obtain ⟨trace, terminal, _⟩ := cancellation entry.base env nonempty timing
      refine ⟨trace, terminal, ?_⟩
      cases terminal with
      | transfer issued bound => exact bound
  concurrency := by
    refine ⟨?_, ?_, ?_, resolvedSample, ?_⟩
    · intro loader table socket act s mid t before after first later phase final env
        entry ready prefixRun suffixRun returned a byte peer
      exact returningPeers entry.base ready prefixRun suffixRun returned a byte peer
    · intro loader table socket act s start mid finish t phase final callerBefore callerAfter
        childBefore childAfter first later env entry ready prefixRun childPC childAway
        childPrefix childSuffix childReturned suffixRun returned a byte peer
      exact childPeers entry.base ready prefixRun childPC childAway childPrefix childSuffix
        childReturned suffixRun returned a byte peer
    · intro loader table socket dest payload s trace timing env entry terminal a byte peer
      exact cancelledPeer entry.base terminal a byte peer
    · intro loader table socket action s entry name
      simp [importTrace, entry.initialized name]
  publicTrace := ⟨returningPublic, runtimeCancelledPublic⟩
  disclosure := by
    refine ⟨?_, runtimeCancelledPublic⟩
    intro loader peer table peerTable socket other act next s u t v trace alternate effects otherEffects
      env otherEnv entry peerEntry ready peerReady same finish peerFinish
    obtain ⟨_, run, returned⟩ := finish
    obtain ⟨_, peerRun, peerReturned⟩ := peerFinish
    exact returningDisclosure entry.base peerEntry.base ready peerReady same run peerRun returned peerReturned
  timing := by
    intro cost loader peer table peerTable socket other act next s u t v trace alternate effects otherEffects
      env otherEnv entry peerEntry ready peerReady same finish peerFinish
    rw [returningPublic loader peer table peerTable socket other act next s u t v trace alternate effects
      otherEffects env otherEnv entry peerEntry ready peerReady same finish peerFinish]
  effects := by
    constructor
    · intro loader table socket act env s t trace effects entry ready finish
      obtain ⟨_, run, returned⟩ := finish
      exact ⟨delivered entry.base ready entry.base.owns run returned,
        fun _ _ peer => delivered entry.base ready (peer_preserves_ownership entry.base.owns peer) run returned⟩
    · intro loader table socket dest payload env s timing trace entry _
      exact ⟨entry.base.owns, rfl, rfl, rfl, rfl⟩

end Discv5.ShellSend.ARM64.MacOS

theorem ARM64.MacOS.discv5_shell_send.equal :
    Discv5.Baseline.Equal Discv5.ShellSend.ARM64.MacOS.requirements :=
  Discv5.ShellSend.ARM64.MacOS.prove
