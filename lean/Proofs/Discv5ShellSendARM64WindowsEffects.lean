import Proofs.Discv5ShellSendARM64WindowsPrefix
import Proofs.Discv5ShellSendARM64WindowsScheduling

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

private theorem childrenDoNotSend (trace : List Discv5.ShellSockaddr.ARM64.Observation) :
    sentCalls (trace.map Observation.child) = [] := by
  induction trace with
  | nil => rfl
  | cons a rest ih => exact ih

private theorem childrenDoNotQuery (trace : List Discv5.ShellSockaddr.ARM64.Observation) :
    errorCalls (trace.map Observation.child) = 0 := by
  induction trace with
  | nil => rfl
  | cons a rest ih => exact ih

theorem Replay.calls {env base stop sendAPI errorAPI phase s t trace effects final}
    (run : Replay env base stop sendAPI errorAPI phase s trace effects final t) :
    sentCalls trace = effects.map SendEffect.call := by
  induction run with
  | done => rfl
  | step _ _ _ _ _ _ ih => exact ih
  | thunk _ _ _ _ _ _ _ ih => exact ih
  | send _ _ _ _ _ _ ih => exact congrArg (List.cons _) ih
  | getError _ _ _ _ _ ih => exact ih
  | child _ _ _ _ ih =>
    simp only [sentCalls, List.filterMap_append]
    rw [show List.filterMap _ _ = [] from childrenDoNotSend _]
    exact ih

private theorem errorsAppend (a b : List Observation) : errorCalls (a ++ b) = errorCalls a + errorCalls b := by
  simp only [errorCalls, List.filter_append, List.length_append]

private theorem expectedQueries (sendAPI errorAPI : Address) (s : State) (socket : Socket)
    (act : Action) (c : Completion) :
    errorCalls (expectedTrace sendAPI errorAPI socket act c s) =
      match route .windows socket act with
      | .rejected _ => 0
      | .issue _ => match c with | .accepted _ => 0 | .rejected _ => 1 := by
  have caller : errorCalls (callerTrace s) = 0 := rfl
  have event : errorCalls (eventWriteTrace s) = 0 := rfl
  have tail : errorCalls (epilogueTrace s) = 0 := rfl
  have setup : errorCalls (sendSetupTrace s) = 0 := rfl
  have checked : errorCalls (statusTrace s.pc) = 0 := rfl
  have error : errorCalls (errorTrace s errorAPI) = 1 := rfl
  have child : errorCalls (throughChild s (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s))) = 0 := by
    simp only [throughChild, errorsAppend, childrenDoNotQuery, caller, show errorCalls (childCallTrace s) = 0 from rfl,
      show errorCalls (familyCheckTrace s) = 0 from rfl, Nat.zero_add]
  cases act with
  | other kind => rfl
  | send dest payload =>
    by_cases empty : (sockaddr .windows socket.family dest).length = 0
    · simp only [expectedTrace, if_pos empty, routeFamilyReject (payload := payload) empty,
        errorsAppend, child, event, tail, Nat.zero_add]
    · have called (c : Completion) :
          errorCalls (callTrace s sendAPI (effect socket dest payload s c).call) = 0 := rfl
      cases c <;> simp only [expectedTrace, if_neg empty, routeIssue (payload := payload) empty,
        issueTrace, errorsAppend, child, setup, called, checked, error, event, tail, Nat.zero_add, Nat.add_zero]

theorem delivered {sendAPI errorAPI table socket act env s t trace effects}
    (e : Entry sendAPI errorAPI table socket act s) (os : env.Ready socket act)
    (done : Finished env sendAPI errorAPI s t trace effects) (owned : Owns table socket) :
    Delivered table socket act trace effects := by
  have facts := complete e os done
  have reference := facts.result
  have queries := facts.traceEq ▸ expectedQueries sendAPI errorAPI s socket act env.completion
  obtain ⟨phase, walk, stopped⟩ := done
  refine ⟨walk.calls, ?_⟩
  cases eq : route .windows socket act with
  | rejected report =>
    have empty := (rejected_result eq reference).2.2
    rw [eq] at queries
    cases effects with
    | nil => exact ⟨rfl, queries, owned, rfl⟩
    | cons step rest => contradiction
  | issue request =>
    have routed : ∃ dest payload, act = .send dest payload ∧
        (sockaddr .windows socket.family dest).length ≠ 0 := by
      cases act with
      | other kind => contradiction
      | send dest payload =>
        refine ⟨dest, payload, rfl, ?_⟩
        intro empty
        have no := (routeFamilyReject (payload := payload) empty).symm.trans eq
        contradiction
    obtain ⟨dest, payload, rfl, present⟩ := routed
    have fields := Decision.issue.inj ((routeIssue (payload := payload) present).symm.trans eq)
    subst request
    have sent : effects = [effect socket dest payload s env.completion] := by
      obtain ⟨events, u, fromChild, _, _⟩ := childContinuation e env
      cases found : env.completion with
      | accepted count =>
        have valid := os _ eq
        have run := acceptOutcome e env fromChild present found (by simpa [found, Completion.Valid] using valid)
        have finished : Finished env sendAPI errorAPI s _ _ _ := ⟨_, run.walk, run.returned⟩
        obtain ⟨_, _, io⟩ := finishedUnique e ⟨phase, walk, stopped⟩ finished
        simpa only [found] using io
      | rejected errno =>
        have run := rejectOutcome e env fromChild present found
        have finished : Finished env sendAPI errorAPI s _ _ _ := ⟨_, run.walk, run.returned⟩
        obtain ⟨_, _, io⟩ := finishedUnique e ⟨phase, walk, stopped⟩ finished
        simpa only [found] using io
    rw [eq] at queries
    refine ⟨env.completion, ?_, (by cases h : env.completion <;> simpa only [h] using queries), .issue owned rfl rfl, .complete owned (os _ eq), rfl⟩
    rw [sent, issuedEffect]

/-- A nonblocking Winsock failure is published after exactly one send and one error query. -/
theorem wouldBlock {sendAPI errorAPI table socket dest payload env s t trace effects}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (present : (sockaddr .windows socket.family dest).length ≠ 0)
    (blocked : env.completion = .rejected 10035)
    (finished : Finished env sendAPI errorAPI s t trace effects) :
    t.readReg64 .x0 = 0#64 ∧ encodeEvent s t {error := 10035} ∧
      (sentCalls trace).length = 1 ∧ errorCalls trace = 1 := by
  have ready : env.Ready socket (.send dest payload) := by
    intro request _
    rw [blocked]
    change 0 < (10035 : UInt32).toNat ∧ (10035 : UInt32).toNat < 2 ^ 31
    decide
  have facts := complete entry ready finished
  have transfer := delivered entry ready finished entry.owns
  have routed := routeIssue (payload := payload) present
  have issued := transfer.2
  rw [routed] at issued
  obtain ⟨_, effectList, _⟩ := issued
  refine ⟨facts.status, ?_, ?_, ?_⟩
  · simpa [publishedEvent, present, blocked, Completion.error] using facts.output
  · have len := congrArg List.length effectList
    simpa [transfer.1, decodedEffects] using len
  · rw [facts.traceEq, expectedQueries, routed, blocked]

private theorem replaceDelivered {table socket act trace effects fd replacement}
    (send : Delivered table socket act trace effects) (peer : PeerMayReplace socket fd) :
    Delivered (replace table fd replacement) socket act trace effects := by
  refine ⟨send.1, ?_⟩
  cases eq : route .windows socket act with
  | rejected report =>
    have h := send.2
    rw [eq] at h
    exact ⟨h.1, h.2.1, peer_preserves_ownership h.2.2.1 peer, h.2.2.2⟩
  | issue request =>
    have h := send.2
    rw [eq] at h
    obtain ⟨c, io, count, issue, complete, pending⟩ := h
    exact ⟨c, io, count, native_send_peer issue peer, native_send_peer complete peer, pending⟩

theorem callerConcurrency : CallerConcurrency := by
  intro sendAPI errorAPI table socket act env s mid t phase final before after first later e os left right stop
  have done : Finished env sendAPI errorAPI s t (before ++ after) (first ++ later) := ⟨_, left.append right, stop⟩
  have facts := complete e os done
  have allowed (ev : Observation) (h : ev ∈ before ++ after) := traceGranted e env.completion ev (facts.traceEq ▸ h)
  constructor
  · intro a b peer
    obtain ⟨stable, patchedLeft⟩ := left.peer e peer b (fun _ _ => rfl)
      (fun ev h => allowed ev (List.mem_append.mpr (.inl h)))
    obtain ⟨_, patchedRight⟩ := right.peer e peer b stable
      (fun ev h => allowed ev (List.mem_append.mpr (.inr h)))
    exact ⟨patchedLeft, patchedRight⟩
  · intro fd replacement peer
    exact replaceDelivered (delivered e os done e.owns) peer

theorem childConcurrency : ChildConcurrency := by
  intro sendAPI errorAPI table socket act env s start mid finish t phase final callerBefore callerAfter childBefore childAfter first later
    e os outer atChild childInside childLeft childRight childEnd tail stopped
  have joined := (childLeft.append childRight).finish childEnd
  have done : Finished env sendAPI errorAPI s t (callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter)
      (first ++ later) := by
    exact ⟨_, by
      rw [List.append_assoc]
      exact outer.append (.child atChild childInside joined tail), stopped⟩
  have facts := complete e os done
  have allowed (ev : Observation) (h : ev ∈ callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter) :=
    traceGranted e env.completion ev (facts.traceEq ▸ h)
  constructor
  · intro a b peer
    obtain ⟨startStable, outerPatched⟩ := outer.peer e peer b (fun _ _ => rfl)
      (fun ev h => allowed ev (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))))
    have allowedChild (ev : Discv5.ShellSockaddr.ARM64.Observation) (h : ev ∈ childBefore ++ childAfter) :=
      allowed (.child ev) (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨ev, h, rfl⟩)))))
    obtain ⟨midStable, patchedLeft⟩ := childSegmentPeer e peer b startStable childLeft
      (fun ev h => allowedChild ev (List.mem_append.mpr (.inl h)))
    obtain ⟨finishStable, patchedRight⟩ := childSegmentPeer e peer b midStable childRight
      (fun ev h => allowedChild ev (List.mem_append.mpr (.inr h)))
    obtain ⟨_, tailPatched⟩ := tail.peer e peer b finishStable
      (fun ev h => allowed ev (List.mem_append.mpr (.inr h)))
    exact ⟨outerPatched, patchedLeft, patchedRight, tailPatched⟩
  · intro fd replacement peer
    exact replaceDelivered (delivered e os done e.owns) peer

end Discv5.ShellSend.ARM64.Windows
