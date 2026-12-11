import ImportedProofs.Discv5SendWhoareyouARM64.ActionSchedule

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Within)
open Discv5.SendPacket.ARM64 (actionEntryState actionPC copyPC action_caller replay_to_action callerCode
  actionCode zeroCode copyCode readRegions headerLoan actionStack actionBytes endpoint input copy_destination_inside)

set_option maxRecDepth 8192

structure QueueScope (s : State) (scope : BorrowScope) : Prop where
  code : ∀ p, (callerCode s).Contains p → scope.protected p
  action : ∀ p, (Discv5.Action.ARM64.callerCode (actionEntryState s)).Contains p → scope.protected p
  zero : ∀ p, (Discv5.Action.ARM64.calleeCode (actionEntryState s)).Contains p → scope.protected p
  copy : ∀ p, (copyCode s).Contains p → scope.protected p
  stack : ∀ p, (Discv5.SendPacket.ARM64.stack s).Contains p → scope.exclusive p
  actionStack : ∀ p, (Discv5.Action.ARM64.frame (actionEntryState s)).Contains p → scope.exclusive p
  header : ∀ p, (headerLoan s).Contains p → scope.protected p
  scratch : ∀ p, (Discv5.Action.ARM64.scratchLoan (actionEntryState s)).Contains p → scope.protected p
  endpoint : ∀ p, (endpoint s).Contains p → scope.protected p
  input : ∀ p, (input s).Contains p → scope.protected p
  buffer : ∀ p, (Discv5.Action.ARM64.loan (actionEntryState s)).Contains p → scope.exclusive p
  record : Discv5.SendPacket.ARM64.Fits s → ∀ p, (actionBytes s).Contains p → scope.exclusive p

structure QueueImages (s : State) (images : Program → Prop) : Prop where
  own : images (Discv5.SendPacket.ARM64.program s.pc)
  action : images (Discv5.Action.ARM64.program (actionPC s.pc))
  zero : images (Discv5.Zero.ARM64.program (Discv5.Action.ARM64.childBase (actionPC s.pc)))
  copy : images (Discv5.Copy.ARM64.program (copyPC s.pc))

private theorem queue_loaded_after {base : Address} {s t : State}
    (image : Discv5.SendPacket.ARM64.ImageLoaded base s.mem) (frame : ExecutableStable s t) :
    Discv5.SendPacket.ARM64.ImageLoaded base t.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := image i
  have same := frame.word (Discv5.Action.ARM64.sitePC base i) exec
  exact ⟨aligned, same.1, same.2.trans word⟩

private theorem queue_replay_awake {base stop : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access} (ran : Discv5.SendPacket.ARM64.Replay base stop s events t)
    (live : t.status = .Running) : s.status = .Running := by
  cases ran with
  | done => exact live
  | next _ awake => exact awake

private theorem copy_held {s c : State} {actual : Nat} {src : Discv5.Baseline.Region} {offset : Nat}
    {resume : Discv5.SendPacket.ARM64.Site} {scope : BorrowScope}
    (entry : Discv5.SendPacket.ARM64.Entry actual s) (fits : Discv5.SendPacket.ARM64.Fits s)
    (spec : Discv5.SendPacket.ARM64.CopySpec s c src offset resume) (held : QueueScope s scope)
    (source : ∀ p, src.Contains p → scope.protected p) :
    (∀ p, Within c.pc 48 p → scope.protected p) ∧
    (∀ p, Within (Discv5.Copy.ARM64.source c) (Discv5.Copy.ARM64.size c) p → scope.protected p) ∧
    (∀ p, Within (Discv5.Copy.ARM64.destination c) (Discv5.Copy.ARM64.size c) p → scope.exclusive p) := by
  refine ⟨?_, ?_, fun p h => held.record fits p (copy_destination_inside entry fits spec h)⟩
  · intro p h
    rw [spec.start] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact held.copy _ (Discv5.Bucket.ARM64.offset_in (entry.codeValid (copyCode s) (by simp [Discv5.SendPacket.ARM64.imageRegions])) hi)
  · intro p h
    rw [spec.src, spec.size] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact source _ (Discv5.Bucket.ARM64.offset_in spec.sourceValid hi)

private theorem enter_write {s : State} {actual : Nat} (entry : Discv5.SendPacket.ARM64.Entry actual s)
    {e : Discv5.Bucket.ARM64.Access} (hit : e ∈ Discv5.SendPacket.ARM64.enterTrace s)
    {addr : Address} {width : Nat} (write : e.write = some (addr, width)) :
    Discv5.SendPacket.ARM64.span (Discv5.SendPacket.ARM64.stack s) addr width := by
  have saved (n : Nat) (fit : n ≤ 5) (found : e ∈ Discv5.Bucket.ARM64.saveTrace s n) :
      Discv5.SendPacket.ARM64.span (Discv5.SendPacket.ARM64.stack s) addr width := by
    induction n with
    | zero => simp [Discv5.Bucket.ARM64.saveTrace] at found
    | succ n ih =>
      simp only [Discv5.Bucket.ARM64.saveTrace, List.mem_append, List.mem_singleton] at found
      rcases found with old | rfl
      · exact ih (by omega) old
      · simp only [Option.some.injEq, Prod.mk.injEq] at write
        obtain ⟨rfl, rfl⟩ := write
        exact Discv5.Action.ARM64.group_span (Discv5.SendPacket.ARM64.stack_valid entry)
          (offset := 16 * (n + 1)) (by change 16 * (n + 1) + 16 ≤ 96; omega)
  simp only [Discv5.SendPacket.ARM64.enterTrace, Discv5.Bucket.ARM64.setupTrace,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ((rfl | rfl) | more) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp only [Option.some.injEq, Prod.mk.injEq] at write
    obtain ⟨rfl, rfl⟩ := write
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Discv5.Action.ARM64.group_span (Discv5.SendPacket.ARM64.stack_valid entry) (offset := 0) (width := 16) (by change 0 + 16 ≤ 96; decide)
  · cases write
  · exact saved 5 (by decide) more
  all_goals cases write

private theorem finish_no_write {s : State} {e : Discv5.Bucket.ARM64.Access}
    (hit : e ∈ Discv5.SendPacket.ARM64.finishTrace s) : e.write = none := by
  have restored (n : Nat) (hit : e ∈ Discv5.SendPacket.ARM64.restoreTrace s n) : e.write = none := by
    induction n with
    | zero => simp [Discv5.SendPacket.ARM64.restoreTrace] at hit
    | succ n ih =>
      simp only [Discv5.SendPacket.ARM64.restoreTrace, List.mem_append, List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact ih old
      · rfl
  simp only [Discv5.SendPacket.ARM64.finishTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rest | rfl | rfl
  · exact restored 5 rest
  · rfl
  · rfl

theorem schedule_queue {s t : State} {actual : Nat} {trace : Discv5.SendPacket.ARM64.Transcript}
    (entry : Discv5.SendPacket.ARM64.Entry actual s) (ran : Discv5.SendPacket.ARM64.Completed s t trace)
    {scope : BorrowScope} {images : Program → Prop} (env : BorrowEnvironment scope (fun _ => True))
    (loaded : QueueImages s images) (held : QueueScope s scope)
    (tick : Nat) (ambient : State) (cpu : CPUProjection s = CPUProjection ambient)
    (cells : SameCellsOn scope.protected s.mem ambient.mem) :
    ∃ out seen, Interleaved images env tick ambient seen out ∧
      seen.length = trace.length ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem ∧ NativeFrame s t := by
  have checked := _root_.ARM64.discv5_send_packet.equal
  have actionChecked := _root_.ARM64.discv5_action.equal
  have copyChecked := _root_.ARM64.discv5_copy.equal
  have granted := (checked.memorySafety actual s t trace entry ran).1
  have returnLive := (checked.abi actual s t trace entry ran).1
  have shape := Discv5.SendPacket.ARM64.complete_shape actionChecked copyChecked entry ran
  have owns (e) (h : Discv5.SendPacket.ARM64.BodyGranted s e)
      (writesInside : ∀ addr width, e.write = some (addr, width) →
        ∀ j < width, scope.exclusive (addr + BitVec.ofNat 64 j)) : QueueGranted scope e := by
    refine ⟨fun j jt => held.code _ (h.2.1 j jt), ?_, ?_⟩
    · intro addr width reads j jt
      rcases (h.2.2.1 addr width reads).1 with stack | header
      · exact .inr (held.stack _ (stack j jt))
      · exact held.header _ (header j jt)
    · exact writesInside
  have fitOwns (fits : Discv5.SendPacket.ARM64.Fits s) (e) (h : Discv5.SendPacket.ARM64.BodyGranted s e) :
      QueueGranted scope e :=
    owns e h (fun addr width write j jt => ((h.2.2.2 addr width write).1).elim
      (fun stack => held.stack _ (stack j jt)) (fun record => held.record fits _ (record j jt)))
  have beforeOwns (e) (hit : e ∈ trace.before) : QueueGranted scope e := by
    have correct := shape.prologue
    rw [correct] at hit
    exact owns e (Discv5.SendPacket.ARM64.enter_granted entry e hit)
      (fun _ _ write j jt => held.stack _ (enter_write entry hit write j jt))
  have afterOwns (e) (hit : e ∈ trace.after) : QueueGranted scope e := by
    have correct := shape.epilogue
    rw [correct] at hit
    exact owns e (Discv5.SendPacket.ARM64.finish_granted entry e hit)
      (fun _ _ write _ _ => by rw [finish_no_write hit] at write; cases write)
  have actionEntry := action_caller entry
  cases ran with
  | @dropped a b c out before branch after act enter atAction link called zero rejected one pc tail returned =>
    obtain ⟨rfl, _⟩ := replay_to_action entry enter atAction
    obtain ⟨as', aEvents, aPath, na, aCPU, aCells, aFrame⟩ := schedule_queue_body enter actionEntry.running
      entry.callerImage env beforeOwns tick ambient cpu cells
    have intoAction := aPath.interleaved loaded.own
    obtain ⟨bs, bEvents, bPath, nb, bCPU, bCells, bFrame⟩ :=
      schedule_action actionEntry called env loaded.action loaded.zero held.action held.zero held.scratch
        held.buffer held.actionStack intoAction.finishTick as' aCPU aCells
    have intoReject := intoAction.append bPath
    have aCode := queue_loaded_after entry.callerImage (aFrame.trans bFrame).code
    have branchShape := shape.branch
    have noFit : ¬Discv5.SendPacket.ARM64.Fits s := by
      intro fits
      rw [if_pos fits] at branchShape
      obtain ⟨v, w, t, _, impossible, _⟩ := branchShape
      change [] = Discv5.SendPacket.ARM64.packetTrace s w at impossible
      cases impossible
    rw [if_neg noFit] at branchShape
    have branchOwns (e) (h : e ∈ branch) : QueueGranted scope e := by
      have eq : branch = [Discv5.SendPacket.ARM64.plain s 16] := branchShape.1
      rw [eq, List.mem_singleton] at h
      subst e
      exact owns _ (Discv5.SendPacket.ARM64.plain_grant entry 16)
        (fun _ _ write _ _ => by cases write)
    obtain ⟨cs, cEvents, cPath, nc, cCPU, cCells, cFrame⟩ := schedule_queue_body rejected (queue_replay_awake tail returnLive) aCode
      env branchOwns
      intoReject.finishTick bs bCPU bCells
    have intoReturn := intoReject.append (cPath.interleaved loaded.own)
    obtain ⟨result, retEvents, ret, nr, retCPU, retCells, retFrame⟩ := schedule_queue_body tail returnLive
      (queue_loaded_after aCode cFrame.code) env afterOwns
      intoReturn.finishTick cs cCPU cCells
    refine ⟨result, _, intoReturn.append (ret.interleaved loaded.own), ?_, retCPU, retCells,
      aFrame.trans (bFrame.trans (cFrame.trans retFrame))⟩
    simp only [Discv5.SendPacket.ARM64.Transcript.length, Discv5.SendPacket.ARM64.Transcript.body,
      List.length_append, List.length_nil, na, nb, nc, nr]
    omega
  | @emitted a b c d e f out before payload packetBatch after act endpointEvents copyEvents
      enter atAction link called nonzero firstPath atCopy endpointLink wroteEndpoint
      secondPath atCopy' packetLink wrotePacket tail returned =>
    obtain ⟨rfl, _⟩ := replay_to_action entry enter atAction
    have first := Discv5.SendPacket.ARM64.endpoint_ready actionChecked entry called nonzero
    obtain ⟨rfl, _⟩ := Discv5.SendPacket.ARM64.replay_to entry firstPath first.path atCopy first.spec.start
      (.inr (Discv5.SendPacket.ARM64.copy_outside entry))
    have second := Discv5.SendPacket.ARM64.packet_ready copyChecked entry first wroteEndpoint
    obtain ⟨rfl, _⟩ := Discv5.SendPacket.ARM64.replay_to entry secondPath second.path atCopy' second.spec.start
      (.inr (Discv5.SendPacket.ARM64.copy_outside entry))
    have c1scope := copy_held entry first.fits first.spec held held.endpoint
    have c2scope := copy_held entry first.fits second.spec held held.input
    have c1entry := Discv5.SendPacket.ARM64.call_copy_entry entry first.boundary first.fits first.spec
    have c2entry := Discv5.SendPacket.ARM64.call_copy_entry entry second.boundary first.fits second.spec
    obtain ⟨as', aEvents, aPath, na, aCPU, aCells, aFrame⟩ := schedule_queue_body enter actionEntry.running
      entry.callerImage env beforeOwns tick ambient cpu cells
    have intoAction := aPath.interleaved loaded.own
    obtain ⟨bs, bEvents, bPath, nb, bCPU, bCells, bFrame⟩ :=
      schedule_action actionEntry called env loaded.action loaded.zero held.action held.zero held.scratch
        held.buffer held.actionStack intoAction.finishTick as' aCPU aCells
    have intoPayload := intoAction.append bPath
    have aCode := queue_loaded_after entry.callerImage (aFrame.trans bFrame).code
    obtain ⟨cs, cEvents, cPath, nc, cCPU, cCells, cFrame⟩ := schedule_queue_body firstPath first.spec.live
      aCode env (fun e h => fitOwns first.fits e (granted e (by simp only [Discv5.SendPacket.ARM64.Transcript.body, List.mem_append]; exact .inl (.inl (.inr h)))))
      intoPayload.finishTick bs bCPU bCells
    have intoFirst := intoPayload.append (cPath.interleaved loaded.own)
    obtain ⟨ds, dEvents, dPath, nd, dCPU, dCells, dCode⟩ := schedule_copy c1entry wroteEndpoint env
      c1scope.1 c1scope.2.1 c1scope.2.2 intoFirst.finishTick cs cCPU cCells
    have dFrame : NativeFrame _ _ := ⟨dCode, copy_platform c1entry wroteEndpoint⟩
    have intoPacket := intoFirst.append (dPath.interleaved (by rw [atCopy]; exact loaded.copy))
    have cCode := queue_loaded_after aCode (cFrame.trans dFrame).code
    obtain ⟨es, eEvents, ePath, ne, eCPU, eCells, eFrame⟩ := schedule_queue_body secondPath second.spec.live
      cCode env (fun e h => fitOwns first.fits e (granted e (by simp only [Discv5.SendPacket.ARM64.Transcript.body, List.mem_append]; exact .inl (.inr h))))
      intoPacket.finishTick ds dCPU dCells
    have intoSecond := intoPacket.append (ePath.interleaved loaded.own)
    obtain ⟨fs, fEvents, fPath, nf, fCPU, fCells, fCode⟩ := schedule_copy c2entry wrotePacket env
      c2scope.1 c2scope.2.1 c2scope.2.2 intoSecond.finishTick es eCPU eCells
    have fFrame : NativeFrame _ _ := ⟨fCode, copy_platform c2entry wrotePacket⟩
    have intoReturn := intoSecond.append (fPath.interleaved (by rw [atCopy']; exact loaded.copy))
    obtain ⟨result, retEvents, ret, nr, retCPU, retCells, retFrame⟩ := schedule_queue_body tail returnLive
      (queue_loaded_after cCode (eFrame.trans fFrame).code) env afterOwns
      intoReturn.finishTick fs fCPU fCells
    refine ⟨result, _, intoReturn.append (ret.interleaved loaded.own), ?_, retCPU, retCells,
      aFrame.trans (bFrame.trans (cFrame.trans (dFrame.trans (eFrame.trans (fFrame.trans retFrame)))))⟩
    simp only [Discv5.SendPacket.ARM64.Transcript.length, Discv5.SendPacket.ARM64.Transcript.body,
      List.length_append, na, nb, nc, nd, ne, nf, nr]
    omega

end Discv5.SendWhoareyou.ARM64
