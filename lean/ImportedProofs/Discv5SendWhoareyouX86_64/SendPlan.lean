import ImportedProofs.Discv5SendWhoareyouX86_64.SendPath

namespace Discv5.SendWhoareyou.X86_64.SendPlan

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.SendPacket.X86_64
open SendPath (CodeBorrow Serial Chunk)
open SendScalar (Body Footprint)

def scopedGrants (scope : BorrowScope) (g : Grants) : Grants where
  executable p := g.executable p ∧ scope.protected p
  readable p := g.readable p ∧ scope.protected p
  writable p := g.writable p ∧ scope.exclusive p

theorem packet_access {g : Grants} {scope : BorrowScope} {s : Cpu} {e : Access}
    (granted : BodyGranted (scopedGrants scope g) s e) :
    Footprint scope e :=
  SendScalar.access_of
    (fun i hi => (granted.1 i hi).2.1.2)
    (fun a n here i hi => (granted.2.1 a n here i hi).2.1.2)
    (fun a n here i hi => (granted.2.2 a n here i hi).2.1.2)

theorem action_access {g : Grants} {scope : BorrowScope} {s : Cpu} {e : Access}
    (granted : NestedActionGranted (scopedGrants scope g) s e) :
    Footprint scope e :=
  SendScalar.access_of
    (fun i hi => (granted.1 i hi).2.1.2)
    (fun a n here i hi => (granted.2.1 a n here i hi).2.1.2)
    (fun a n here i hi => (granted.2.2 a n here i hi).2.1.2)

theorem zero_access {g : Grants} {scope : BorrowScope} {s : Cpu} {e : Discv5.Zero.X86_64.Observation}
    (granted : NestedZeroGranted (scopedGrants scope g) s e) :
    CallAccess scope (ZeroSchedule.Accesses e) :=
  ZeroSchedule.authority
    (fun i hi => (granted.1 i hi).2.1.2)
    (fun a n here i hi => (granted.2.1 a n here i hi).2.1.2)
    (fun a here => (granted.2.2 a here).2.1.2)

theorem copy_access {g : Grants} {scope : BorrowScope} {s : Cpu} {source : Discv5.Baseline.Region}
    {e : Discv5.Copy.X86_64.Observation}
    (granted : NestedCopyGranted (scopedGrants scope g) s source e) :
    CallAccess scope (CopySchedule.Accesses e) := by
  refine ⟨?_, fun p here => (granted.2.2 p here).2.2, fun _ h => h, fun _ h => h⟩
  rintro p (⟨i, hi, rfl⟩ | ⟨addr, n, here, i, hi, rfl⟩)
  · exact (granted.1 i hi).2.2
  · exact (granted.2.1 addr n here i hi).2.2

structure Code (scope : BorrowScope) (base : Val) : Prop where
  send : CodeBorrow scope base (Body.image .sendPacket).length
  action : CodeBorrow scope (actionPC base) (Body.image .reserveAction).length
  copy : CodeBorrow scope (copyPC base) Discv5.Copy.Image.x86_64.length
  zero : CodeBorrow scope (zeroPC base) Discv5.Zero.X86_64.image.length

structure Resident (send : Val) (m : Mem) : Prop where
  sendImage : Body.sendPacket.loaded send m
  actionImage : Body.reserveAction.loaded (actionPC send) m

theorem Resident.after {scope : BorrowScope} {send : Val} {s out : Cpu} {trace : List SendPath.Trace}
    (resident : Resident send s.mem) (safe : Code scope send) (run : Serial scope send s trace out) :
    Resident send out.mem := by
  refine ⟨?_, ?_⟩
  · unfold Body.loaded
    rw [← resident.sendImage]
    exact Body.memory_overlay (fun i here => run.frame _ (safe.send i here).2)
  · unfold Body.loaded
    rw [← resident.actionImage]
    exact Body.memory_overlay (fun i here => run.frame _ (safe.action i here).2)

def actionChunks : Discv5.Action.X86_64.Transcript → List SendPath.Trace
  | .rejected body => [.body .reserveAction body]
  | .appended lead child tail => [.body .reserveAction lead, .zero child, .body .reserveAction tail]

def packetChunks (trace : Transcript) : List SendPath.Trace :=
  [.body .sendPacket trace.before] ++ actionChunks trace.action ++
    [.body .sendPacket trace.payload, .copy trace.endpointCopy, .body .sendPacket trace.packetSetup,
      .copy trace.copy, .body .sendPacket trace.after]

theorem action_reserve {g : Grants} {scope : BorrowScope} {initial s out : Cpu} {trace : Discv5.Action.X86_64.Transcript}
    (initialPC : s.rip = actionPC initial.rip)
    (resident : Resident initial.rip s.mem) (safe : Code scope initial.rip)
    (run : Discv5.Action.X86_64.Completed s out trace)
    (bodyRights : ∀ e ∈ trace.body, NestedActionGranted (scopedGrants scope g) initial e)
    (zeroRights : ∀ e ∈ trace.child, NestedZeroGranted (scopedGrants scope g) initial e) :
    Serial scope initial.rip s (actionChunks trace) out ∧
      ((actionChunks trace).map SendPath.Trace.length).sum = trace.length := by
  have ready : Body.reserveAction.loaded (actionPC initial.rip) s.mem := resident.actionImage
  have code : CodeBorrow scope (actionPC initial.rip) (Body.image .reserveAction).length := safe.action
  cases run with
  | rejected ran returns =>
    let first := Chunk.body (SendScalar.action_replay (initialPC ▸ ran)) ready code (fun e h => action_access (bodyRights e h))
    exact ⟨.cons first (.nil _), by simp [actionChunks, SendPath.Trace.length, Discv5.Action.X86_64.Transcript.length,
      Discv5.Action.X86_64.Transcript.body, Discv5.Action.X86_64.Transcript.child]⟩
  | @appended a b t before after zero starter target link zeroed fin returns =>
    have first := Chunk.body (SendScalar.action_replay (initialPC ▸ starter)) ready code
      (fun e h => action_access (bodyRights e (List.mem_append_left _ h)))
    have zeroPC : a.rip = Discv5.SendPacket.X86_64.zeroPC initial.rip := by
      rw [target, initialPC]
      rfl
    have zeros := Chunk.zero (zeroPC ▸ zeroed.1) safe.zero (fun e h => zero_access (zeroRights e h))
    have steps : Serial scope initial.rip s [.body .reserveAction before, .zero zero] b :=
      .cons first (.cons zeros (.nil _))
    have live := resident.after safe steps
    have finish := Chunk.body (SendScalar.action_replay (initialPC ▸ fin)) live.actionImage code
      (fun e h => action_access (bodyRights e (List.mem_append_right _ h)))
    exact ⟨steps.append (.cons finish (.nil _)), by
      simp [actionChunks, SendPath.Trace.length, Discv5.Action.X86_64.Transcript.length, Discv5.Action.X86_64.Transcript.body,
        Discv5.Action.X86_64.Transcript.child, Nat.add_assoc, Nat.add_comm]⟩

private theorem body_path {g : Grants} {scope : BorrowScope} {initial s out : Cpu} {events : List Access}
    (ran : Replay initial.rip (continuation initial) s events out)
    (resident : Resident initial.rip s.mem) (safe : Code scope initial.rip)
    (rights : ∀ e ∈ events, BodyGranted (scopedGrants scope g) initial e) :
    Serial scope initial.rip s [.body .sendPacket events] out :=
  .cons (.body (SendScalar.packet_replay ran) resident.sendImage safe.send
    (fun e h => packet_access (rights e h))) (.nil _)

private theorem copy_path {g : Grants} {scope : BorrowScope} {initial s out : Cpu}
    {source : Discv5.Baseline.Region} {events : List Discv5.Copy.X86_64.Observation}
    (atPC : s.rip = copyPC initial.rip)
    (ran : Discv5.Copy.X86_64.Completed s out events) (safe : Code scope initial.rip)
    (rights : ∀ e ∈ events, NestedCopyGranted (scopedGrants scope g) initial source e) :
    Serial scope initial.rip s [.copy events] out :=
  .cons (.copy (atPC ▸ ran.1) safe.copy (fun e h => copy_access (rights e h))) (.nil _)

theorem packet_plan {g : Grants} {scope : BorrowScope} {s out : Cpu} {actual : Nat} {trace : Transcript}
    (entry : Entry (scopedGrants scope g) actual s) (safe : Code scope s.rip)
    (ran : Completed s out trace) :
    Serial scope s.rip s (packetChunks trace) out ∧
      ((packetChunks trace).map SendPath.Trace.length).sum = trace.length := by
  have resident : Resident s.rip s.mem := ⟨entry.image, entry.actionImage⟩
  obtain ⟨body, actionBody, zero, endCopy, payloadCopy⟩ :=
    _root_.X86_64.discv5_send_packet.equal.memorySafety _ _ _ _ _ entry ran
  cases ran with
  | @dropped a b c final before branch after action start actionPC _ reserved zeroRax selected steps atExit finish returns =>
    have setup := body_path start resident safe
      (fun e h => body e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))
    obtain ⟨actionRun, actionCost⟩ :=
      action_reserve actionPC (resident.after safe setup) safe reserved actionBody zero
    let initialPath := setup.append actionRun
    have dropped := body_path selected (resident.after safe initialPath) safe
      (fun e h => body e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
    let sofar := initialPath.append dropped
    have restore := body_path finish (resident.after safe sofar) safe
      (fun e h => body e (List.mem_append_right _ h))
    have emptyCopy : Chunk scope s.rip c (.copy []) c :=
      .copy (stop := c.rip) (.done _) safe.copy (fun _ h => (List.not_mem_nil h).elim)
    have emptyBody : Chunk scope s.rip c (.body .sendPacket []) c :=
      .body (stop := c.rip) (.done _) (resident.after safe sofar).sendImage safe.send (fun _ h => (List.not_mem_nil h).elim)
    have copyThenEnd := Serial.cons emptyCopy restore
    have noPacket := Serial.cons emptyBody copyThenEnd
    have noEndpoint := Serial.cons emptyCopy noPacket
    refine ⟨?_, ?_⟩
    · simpa only [packetChunks, List.append_assoc] using sofar.append noEndpoint
    simp [packetChunks, SendPath.Trace.length, Transcript.length, Transcript.body, actionCost]
    omega
  | @emitted a b c d e f final before payload packetSetup after action endpointCopied copied
      start actionPC _ reserved notZero initialPath endpointPC _ endpointRan next packetPC _ packetRan finish returns =>
    have setup := body_path start resident safe
      (fun e h => body e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))
    obtain ⟨actionRun, actionCost⟩ :=
      action_reserve actionPC (resident.after safe setup) safe reserved actionBody zero
    let stage0 := setup.append actionRun
    have endpoint := body_path initialPath (resident.after safe stage0) safe
      (fun e h => body e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
    let stage1 := (stage0.append endpoint).append (copy_path endpointPC endpointRan safe endCopy)
    have packet := body_path next (resident.after safe stage1) safe
      (fun e h => body e (List.mem_append_left _ (List.mem_append_right _ h)))
    let stage2 := (stage1.append packet).append (copy_path packetPC packetRan safe payloadCopy)
    have restore := body_path finish (resident.after safe stage2) safe
      (fun e h => body e (List.mem_append_right _ h))
    refine ⟨?_, ?_⟩
    · simpa only [packetChunks, List.append_assoc] using stage2.append restore
    simp [packetChunks, SendPath.Trace.length, Transcript.length, Transcript.body, actionCost]
    omega

end Discv5.SendWhoareyou.X86_64.SendPlan
