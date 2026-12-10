import Proofs.Discv5ShellSendARM64LinuxPrefix

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem stepCall (c : Completion) (s : State) (ins : Instr) :
    sentCalls [observe s ins] = (effects c s ins).map SendEffect.call := by
  unfold effects observe
  split <;> rfl

private theorem childrenDoNotSend (trace : List Discv5.ShellSockaddr.ARM64.Observation) :
    sentCalls (trace.map Observation.child) = [] := by
  induction trace with
  | nil => rfl
  | cons a rest ih =>
    change sentCalls (rest.map Observation.child) = _
    exact ih

theorem Replay.calls {c base stop s t trace effects} (run : Replay c base stop s trace effects t) :
    sentCalls trace = effects.map SendEffect.call := by
  induction run with
  | done => rfl
  | @step s t trace effects ins i live away pos fetch tail ih =>
    change sentCalls ([observe s ins] ++ trace) = _
    unfold sentCalls at *
    rw [List.filterMap_append, List.map_append, ih]
    exact congrArg (· ++ _) (stepCall c s ins)
  | child _ _ done rest ih =>
    simp only [sentCalls, List.filterMap_append]
    rw [show List.filterMap _ _ = [] from childrenDoNotSend _]
    exact ih

theorem delivered {table socket act c s t trace effects}
    (e : Entry table socket act s) (os : EnvironmentReady socket act c)
    (done : Finished c s t trace effects) (owned : Owns table socket) :
    Delivered table socket act trace effects := by
  have facts := complete e os done
  have reference := facts.result
  refine ⟨done.1.calls, ?_⟩
  cases eq : route .linux socket act with
  | rejected report =>
    have empty := (rejected_result eq reference).2.2
    cases effects with
    | nil => exact ⟨rfl, owned, rfl⟩
    | cons step rest => contradiction
  | issue request =>
    obtain ⟨completion, valid, _, _, sent⟩ := issued_result eq reference
    have fd : request.descriptor = socket.descriptor ∧ request.identity = socket.identity := by
      cases act with
      | other kind => contradiction
      | send dest payload =>
        have present : (Discv5.ShellSockaddr.sockaddr .linux socket.family dest).length ≠ 0 := by
          intro bad
          have no := (routeFamilyReject (payload := payload) bad).symm.trans eq
          contradiction
        have fields := Decision.issue.inj ((routeIssue (payload := payload) present).symm.trans eq)
        subst request
        exact ⟨rfl, rfl⟩
    exact ⟨completion, sent, .issue owned fd.1 fd.2, .complete owned valid, rfl⟩

private theorem replaceDelivered {table socket act trace effects fd replacement}
    (send : Delivered table socket act trace effects) (peer : PeerMayReplace socket fd) :
    Delivered (replace table fd replacement) socket act trace effects := by
  refine ⟨send.1, ?_⟩
  cases eq : route .linux socket act with
  | rejected report =>
    have h := send.2
    rw [eq] at h
    exact ⟨h.1, peer_preserves_ownership h.2.1 peer, h.2.2⟩
  | issue request =>
    have h := send.2
    rw [eq] at h
    obtain ⟨c, io, issue, complete, pending⟩ := h
    exact ⟨c, io, native_send_peer issue peer, native_send_peer complete peer, pending⟩

theorem callerConcurrency : CallerConcurrency := by
  intro table socket act c s mid t before after first later e os left right stop
  have done : Finished c s t (before ++ after) (first ++ later) := ⟨left.append right, stop⟩
  have facts := complete e os done
  have allowed (ev : Observation) (h : ev ∈ before ++ after) := traceGranted e c ev (facts.traceEq ▸ h)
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
  intro table socket act c s start mid finish t callerBefore callerAfter childBefore childAfter first later
    e os outer atChild childInside childLeft childRight childEnd tail stopped
  have joined := (childLeft.append childRight).finish childEnd
  have done : Finished c s t (callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter)
      (first ++ later) := by
    exact ⟨by
      rw [List.append_assoc]
      exact outer.append (.child atChild childInside joined tail), stopped⟩
  have facts := complete e os done
  have allowed (ev : Observation) (h : ev ∈ callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter) :=
    traceGranted e c ev (facts.traceEq ▸ h)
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

end Discv5.ShellSend.ARM64.Linux
