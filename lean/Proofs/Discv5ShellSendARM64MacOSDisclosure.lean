import Proofs.Discv5ShellSendARM64MacOSPublic

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 5500

def publishedEvent (socket : Socket) (action : Action) (completion : Completion) : SentEvent :=
  match action with
  | .other _ => {error := 22}
  | .send dest _ =>
    if (sockaddr .macos socket.family dest).length = 0 then {error := 47}
    else {error := completion.error}

theorem eventPublic {loader peer s u socket other act next c d}
    (same : PublicEq loader peer s u socket other act next c d) :
    publishedEvent socket act c = publishedEvent other next d := by
  cases act with
  | other kind =>
    cases next with
    | other otherKind => rfl
    | send dest payload => cases congrArg Prod.snd same.shape
  | send dest payload =>
    cases next with
    | other kind => cases congrArg Prod.snd same.shape
    | send target otherPayload =>
      have tag := congrArg Prod.fst (Option.some.inj (congrArg Prod.snd same.shape))
      simp only [publishedEvent, layoutLengthPublic same.family tag, same.error]

theorem Replay.effectCompletion {loader env base stop phase final s t trace effects}
    (execution : Replay env loader base stop phase s trace effects final t) :
    ∀ e ∈ effects, e.completion = env.completion := by
  induction execution with
  | done => simp
  | step _ _ _ _ _ _ ih => exact ih
  | loaderStep _ _ _ _ _ _ _ ih => exact ih
  | child _ _ _ _ ih => exact ih
  | bind _ _ _ _ _ _ ih => exact ih
  | send _ _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | tail
    · rfl
    · exact ih e tail
  | errno _ _ _ _ _ ih => exact ih

private theorem resultEvent {socket act completion event effects}
    (result : Result .macos socket act 0 event (decodedEffects socket effects))
    (same : ∀ e ∈ effects, e.completion = completion) :
    event = publishedEvent socket act completion := by
  generalize exactEffects : decodedEffects socket effects = emitted at result
  cases result with
  | rejected routed =>
    cases act with
    | other kind =>
      have e := Decision.rejected.inj routed
      exact e.symm
    | send dest payload =>
      by_cases mismatch : (sockaddr .macos socket.family dest).length = 0
      · simp only [route, if_pos mismatch] at routed
        simpa [publishedEvent, mismatch, unsupportedFamily] using (Decision.rejected.inj routed).symm
      · simp [route, mismatch] at routed
  | @os request accepted routed permits =>
    have complete : accepted = completion := by
      have member : (request, accepted) ∈ decodedEffects socket effects := by
        rw [exactEffects]
        exact List.mem_cons_self
      unfold decodedEffects at member
      obtain ⟨e, seen, pair⟩ := List.mem_map.mp member
      exact (congrArg Prod.snd pair).symm.trans (same e seen)
    subst completion
    cases act with
    | other => cases routed
    | send dest payload =>
      by_cases mismatch : (sockaddr .macos socket.family dest).length = 0
      · simp [route, mismatch] at routed
      · simp [publishedEvent, mismatch]

theorem returningDisclosure {loader peer table peerTable socket other act next s u t v
    trace alternate effects otherEffects phase last} {env otherEnv : Environment}
    (entry : Entry loader table socket act s) (peerEntry : Entry peer peerTable other next u)
    (ready : env.Ready socket act) (peerReady : otherEnv.Ready other next)
    (same : PublicEq loader peer s u socket other act next env.completion otherEnv.completion)
    (run : Replay env loader s.pc (continuation s) .idle s trace effects phase t)
    (peerRun : Replay otherEnv peer u.pc (continuation u) .idle u alternate otherEffects last v)
    (returned : t.pc = continuation s) (peerReturned : v.pc = continuation u) :
    trace = alternate ∧ t.readReg64 .x0 = v.readReg64 .x0 ∧
      ∃ event, encodeEvent s t event ∧ encodeEvent u v event ∧ MemoryFrame loader s t ∧ MemoryFrame peer u v := by
  obtain ⟨event, facts, result, bound, canonical⟩ := returnedCanonical entry ready run returned
  obtain ⟨otherEvent, peerFacts, peerResult, peerBound, peerCanonical⟩ :=
    returnedCanonical peerEntry peerReady peerRun peerReturned
  have first := resultEvent result run.effectCompletion
  have second := resultEvent peerResult peerRun.effectCompletion
  have sameOutput := first.trans ((eventPublic same).trans second.symm)
  exact ⟨canonical.trans ((expectedPublic entry peerEntry ready peerReady same).trans peerCanonical.symm),
    facts.status.trans peerFacts.status.symm, event, facts.output, sameOutput.symm ▸ peerFacts.output,
    facts.frame, peerFacts.frame⟩


private theorem cancelledPrefix {loader env socket dest payload s timing trace}
    (terminal : Terminal loader env socket dest payload s timing trace timing.effects)
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0) :
    expectedTrace loader s socket (.send dest payload) (.accepted 0) =
      trace ++ ([.ordinary ⟨sitePC s.pc 30, none, none⟩] ++ epilogueTrace s) := by
  cases terminal with
  | transfer issued bound =>
    simp only [expectedTrace, if_neg nonempty, acceptedTrace, issued.canonical, issued.target,
      issued.args, List.append_assoc]

private theorem readyZero (env : Environment) (socket : Socket)
    (dest : Discv5.ShellSockaddr.UDPEndpoint) (payload : List UInt8)
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0) :
    ({env with completion := .accepted 0} : Environment).Ready socket (.send dest payload) := by
  intro request route
  have same : requestFor socket dest payload = request := by
    simp [Discv5.ShellSend.route, nonempty, requestFor] at route ⊢
    exact route
  rw [← same]
  exact Nat.zero_le _

theorem cancelledDisclosure {loader peer table peerTable socket other dest target payload bytes s u
    trace alternate timing} {env otherEnv : Environment}
    (entry : Entry loader table socket (.send dest payload) s)
    (peerEntry : Entry peer peerTable other (.send target bytes) u)
    (same : PublicEq loader peer s u socket other (.send dest payload) (.send target bytes)
      (.accepted 0) (.accepted 0))
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0)
    (peerNonempty : (sockaddr .macos other.family target).length ≠ 0)
    (terminal : Terminal loader env socket dest payload s timing trace timing.effects)
    (peerTerminal : Terminal peer otherEnv other target bytes u timing alternate timing.effects) :
    trace = alternate := by
  have publicTrace := expectedPublic entry peerEntry (readyZero env socket dest payload nonempty)
    (readyZero otherEnv other target bytes peerNonempty) same
  have first := cancelledPrefix terminal nonempty
  have second := cancelledPrefix peerTerminal peerNonempty
  change expectedTrace loader s socket (.send dest payload) (.accepted 0) =
    expectedTrace peer u other (.send target bytes) (.accepted 0) at publicTrace
  rw [first, second] at publicTrace
  have lengths := congrArg List.length publicTrace
  simp only [List.length_append, epilogueTrace, List.length_cons, List.length_nil] at lengths
  have prefixLength : trace.length = alternate.length := by omega
  have projected := congrArg (List.take trace.length) publicTrace
  simp only [List.take_append_of_le_length (Nat.le_refl trace.length), List.take_length] at projected
  rw [prefixLength, List.take_append_of_le_length (Nat.le_refl alternate.length), List.take_length] at projected
  exact projected

end Discv5.ShellSend.ARM64.MacOS
