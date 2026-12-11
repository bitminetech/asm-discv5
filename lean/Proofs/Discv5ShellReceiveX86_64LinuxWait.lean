import Proofs.Discv5ShellReceiveX86_64LinuxNative

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (ClockCompletion)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

structure BodyState (s u : Cpu) : Prop where
  live : u.ms = none
  frame : Frame s u
  stack : u.regs.rsp = s.regs.rsp - 216
  socketPtr : u.regs.rbx = s.regs.rdi
  deadlinePtr : u.regs.rbp = s.regs.rsi
  eventPtr : u.regs.r12 = s.regs.rdx
  direction : u.flags.df = false
  saved : SavedWords s u.mem

theorem firstClock_state {g table socket deadline s} (e : Entry g table socket deadline s)
    (completion : ClockCompletion) :
    ∃ u trace, Replay s.rip (continuation s) s.regs.rsp s trace [.clock completion] u ∧
      BodyState s u ∧ u.rip = pcAt s.rip ⟨11, by decide⟩ ∧
      u.regs.rax = Discv5.ShellNow.reference completion.reply ∧ trace.length ≤ 28 ∧ TraceWithin s trace := by
  let child := firstClock s
  obtain ⟨t, trace, run, rip, ref, traceBound⟩ := checked_first_clock e completion
  have childStable := firstClock_frame e
  obtain ⟨childRip, childSp, childMem, _⟩ := firstClock_shape e
  have facts := checked_clock_exit childStable childSp (firstClock_entry e) completion run
  have childRunning : child.rip ≠ continuation s := by
    intro hit
    have within : (clockText s.rip).Contains child.rip := by
      change (clockText s.rip).Contains (clockBase s.rip)
      simpa only [BitVec.add_zero] using Discv5.Bucket.X86_64.offset_in e.clockCodeValid
        (show 0 < (clockText s.rip).size from by change 0 < 61; decide)
    exact e.returnOutside (.inr (.inl (hit ▸ within)))
  have afterCall := Replay.clock completion childRip childRunning (.inl (firstClock_link e)) childSp run (Replay.done t)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rb, rp, r12, _⟩ := setup_facts e
  have srb : child.regs.rbx = s.regs.rdi := rb
  have srp : child.regs.rbp = s.regs.rsi := rp
  have sr12 : child.regs.r12 = s.regs.rdx := r12
  have d : child.flags.df = false := by
    have d := e.direction
    simpa [child, firstClock, savedEvent, savedDeadline, savedContext, allocated, afterPush,
      allocInstruction, contextInstruction, deadlineInstruction, eventInstruction, step, Cpu.stopped,
      e.live, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      wellFormed2, Operand.isMem, Flags.sub, Flags.fromResult, Cpu.push, Cpu.writeMem] using d
  have saved : SavedWords s child.mem := by
    rw [childMem]
    apply SavedWords.preserve e _ (local_call_store e _ _)
    intro i used
    exact saved_word (by have := e.stackRoom; omega)
      6 (by decide) used
  refine ⟨t, _, (prepare e).append afterCall, ⟨facts.live, facts.frame, facts.rsp, ?_, ?_, ?_, facts.direction.trans d, SavedWords.preserve e saved facts.localFrame⟩,
    rip, ref, ?_, ?_⟩
  · exact (facts.calleeSaves .rbx (by simp)).trans srb
  · exact (facts.calleeSaves .rbp (by simp)).trans srp
  · exact (facts.calleeSaves .r12 (by simp)).trans sr12
  · simpa [pushTrace] using traceBound
  · simpa only [List.append_nil] using (prepare_within e).append
      (checked_clock_trace e childRip childSp (firstClock_entry e) completion run)

theorem confirmClock_state {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (pc : u.rip = pcAt s.rip ⟨40, by decide⟩)
    (completion : ClockCompletion) :
    ∃ v trace, Replay s.rip (continuation s) s.regs.rsp u trace [.clock completion] v ∧
      BodyState s v ∧ v.rip = pcAt s.rip ⟨41, by decide⟩ ∧
      v.regs.rax = Discv5.ShellNow.reference completion.reply ∧ v.regs.r13 = u.regs.r13 ∧ trace.length ≤ 18 ∧ TraceWithin s trace := by
  let child := confirmClock s u
  obtain ⟨called, childEntry, childFrame, childSp, childLink, childLocal⟩ :=
    confirm_clock_call e pc body.live body.stack body.frame
  obtain ⟨v, childTrace, run, bound, _, _⟩ :=
    X86_64.Linux.discv5_shell_now.equal.termination _ completion _ childEntry
  have facts := checked_clock_exit childFrame childSp childEntry completion run
  have childRunning : child.rip ≠ continuation s := by
    intro hit
    have within : (clockText s.rip).Contains child.rip := by
      change (clockText s.rip).Contains (clockBase s.rip)
      simpa only [BitVec.add_zero] using Discv5.Bucket.X86_64.offset_in e.clockCodeValid
        (show 0 < (clockText s.rip).size from by change 0 < 61; decide)
    exact e.returnOutside (.inr (.inl (hit ▸ within)))
  have afterCall := Replay.clock completion (rfl : child.rip = clockBase s.rip) childRunning
    (.inr childLink) childSp run (Replay.done v)
  refine ⟨v, _, called.append afterCall,
    ⟨facts.live, facts.frame, facts.rsp, ?_, ?_, ?_, facts.direction.trans body.direction,
      SavedWords.preserve e (SavedWords.preserve e body.saved childLocal) facts.localFrame⟩,
    facts.resume.trans childLink, facts.result, ?_, ?_, ?_⟩
  · exact (facts.calleeSaves .rbx (by simp)).trans body.socketPtr
  · exact (facts.calleeSaves .rbp (by simp)).trans body.deadlinePtr
  · exact (facts.calleeSaves .r12 (by simp)).trans body.eventPtr
  · exact facts.calleeSaves .r13 (by simp)
  · simpa using Nat.succ_le_succ bound
  · have caller : TraceWithin s [.user (observe u callConfirmClock)] := by
      apply TraceWithin.single
      refine ⟨parent_fetch_within (length := 5) e pc (by decide), AccessWithin.writeOnly rfl rfl ?_⟩
      intro i fit
      left
      change (frame s.regs.rsp).Contains (u.regs.rsp - 8 + BitVec.ofNat 64 i)
      rw [body.stack, BitVec.sub_sub]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        stack_span e (width := 224) (off := 0) (i := i) (by decide) (by omega)
    simpa only [List.append_nil] using caller.append
      (checked_clock_trace e (child := child) rfl childSp childEntry completion run)

theorem run_first_clock_and_setup {g table socket deadline s} (e : Entry g table socket deadline s)
    (completion : ClockCompletion) :
    let now := Discv5.ShellNow.reference completion.reply
    let d := delta deadline.toBitVec now
    ∃ v trace, Replay s.rip (continuation s) s.regs.rsp s trace [.clock completion] v ∧
      BodyState s v ∧ v.rip = pcAt s.rip ⟨24, by decide⟩ ∧
      v.regs.r14 = d ∧ v.regs.rdx = secondsPointer v ∧
      v.mem.readSize .q (secondsPointer v) = BitVec.ofNat 64 (d.toNat / 1000) ∧
      v.mem.readSize .q (nanosecondsPointer v) = BitVec.ofNat 64 (d.toNat % 1000) * 1000000 ∧ trace.length ≤ 41 ∧ TraceWithin s trace := by
  dsimp only
  obtain ⟨u, tr, r, b, ip, now, bound, inside⟩ := firstClock_state e completion
  let time := Discv5.ShellNow.reference completion.reply
  obtain ⟨run, pc, live, stable, regs, df, sec, nanos, setupLocal, setupWithin⟩ :=
    finite_wait_setup e time ip b.live b.deadlinePtr b.frame now b.stack
  let v := finiteSetup deadline.toBitVec time u
  have sp' := congrArg Regs.rsp regs
  have sp : v.regs.rsp = u.regs.rsp := sp'
  have breg := congrArg Regs.rbx regs
  have preg := congrArg Regs.rbp regs
  have ereg := congrArg Regs.r12 regs
  have dreg := congrArg Regs.r14 regs
  have treg := congrArg Regs.rdx regs
  have sP : secondsPointer v = secondsPointer u := by simp [secondsPointer, sp]
  have nP : nanosecondsPointer v = nanosecondsPointer u := by simp [nanosecondsPointer, sp]
  refine ⟨v, _, r.append run, ⟨live, stable, sp.trans b.stack, ?_, ?_, ?_, df.trans b.direction, SavedWords.preserve e b.saved setupLocal⟩,
    pc, ?_, ?_, ?_, ?_, ?_, inside.append setupWithin⟩
  · exact breg.trans b.socketPtr
  · exact preg.trans b.deadlinePtr
  · exact ereg.trans b.eventPtr
  · exact dreg
  · exact treg.trans sP.symm
  · rw [sP]
    exact sec
  · rw [nP]
    exact nanos
  · have setup : (finiteSetupTrace deadline.toBitVec time u).length ≤ 13 := by
      simp [finiteSetupTrace, deltaTrace, splitTrace, timespecTrace] <;> split <;> simp
    simp only [List.length_append]
    omega

/-- One native completion for the actual poll request. Writeback of the
remaining timespec is independent of whether a signal or descriptor completed
the wait. A successful descriptor result counts one descriptor even when
several revents bits are set. -/
structure PollReceipt (request : PollRequest) (c : PollCompletion) : Prop where
  reply : c.reply.Valid .linux request
  events : match c.reply with
    | .timedOut => c.revents = some 0
    | .signaled bits => c.revents = some bits.toBitVec
    | .failed _ => c.revents = none ∨ c.revents = some 0
  noResidual : request.interval = .infinite → c.residual = none
  normalizedResidual : ∀ sec ns, c.residual = some (sec, ns) →
    sec.toNat < 2 ^ 63 ∧ ns.toNat < 1000000000

def PollResume (base : Val) (completion : PollCompletion) (elapsed : Val) : Val :=
  match completion.reply with
  | .failed _ => pcAt base ⟨75, by decide⟩
  | .signaled _ => pcAt base ⟨46, by decide⟩
  | .timedOut => if elapsed = 0 then pcAt base ⟨77, by decide⟩ else pcAt base ⟨40, by decide⟩

theorem poll_body {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (pc : u.rip = pcAt s.rip ⟨24, by decide⟩)
    (timeout : u.regs.rdx = 0 ∨ u.regs.rdx = secondsPointer u)
    (completion : PollCompletion) {interval : Interval}
    (receipt : PollReceipt ⟨socket, interval⟩ completion) :
    ∃ v trace call,
      Replay s.rip (continuation s) s.regs.rsp u trace [.poll call completion] v ∧
      BodyState s v ∧ v.rip = PollResume s.rip completion u.regs.r14 ∧
      v.regs.rax = completion.register ∧
      (match completion.reply with | .failed _ => True | _ => v.regs.r13 = 0) ∧
      call = ⟨271, pollDescriptorPointer u, 1, u.regs.rdx, 0, 8,
        socket.descriptor.toBitVec.truncate 32, 1, if u.regs.rdx = 0 then none else
          some (u.mem.readSize .q (secondsPointer u), u.mem.readSize .q (nanosecondsPointer u))⟩ ∧ trace.length ≤ 16 ∧ TraceWithin s trace := by
  let p := pollSetupState u 8
  let w := returnFromTrap p completion.register completion.savedFlags (completion.write p)
  have fd : u.mem.readSize .q u.regs.rbx = socket.descriptor.toBitVec :=
    body.socketPtr ▸ socket_word e body.frame
  obtain ⟨_, _, setupMem, regs, df⟩ := poll_layout pc body.live _ fd 8 (by decide)
  obtain ⟨rhead, pp, pl, pf, number, call⟩ :=
    poll_arguments_exact e pc body.live body.stack body.frame body.socketPtr timeout
  have rPoll := poll_trap_replay e pl pf pp number completion
  have sp := congrArg Regs.rsp regs
  have rb := congrArg Regs.rbx regs
  have rp := congrArg Regs.rbp regs
  have r12 := congrArg Regs.r12 regs
  have r14 : p.regs.r14 = u.regs.r14 := by
    have equal := congrArg Regs.r14 regs
    exact equal
  have rdx := congrArg Regs.rdx regs
  have fdp := congrArg Regs.rdi regs
  have placed : p.regs.rdi = s.regs.rsp - 216 + 136 := by
    change p.regs.rdi = pollDescriptorPointer u at fdp
    rw [fdp]
    simp [pollDescriptorPointer, body.stack]
  have timeoutP : p.regs.rdx = 0 ∨ p.regs.rdx = s.regs.rsp - 216 + 144 := by
    change p.regs.rdx = u.regs.rdx at rdx
    rcases timeout with zero | ptr
    · exact .inl (rdx.trans zero)
    · exact .inr (by rw [rdx, ptr]; simp [secondsPointer, body.stack])
  have wp : w.rip = pcAt s.rip ⟨33, by decide⟩ := by
    change p.rip + 2 = _
    rw [pp]
    simp [pcAt, offsets, BitVec.add_assoc]
  have wl : w.ms = none := pl
  have wf : Frame s w := LocalFrame.weak pf (poll_frame e placed timeoutP completion)
  have pLocal : LocalFrame s u.mem p.mem := by
    rw [setupMem]
    exact (local_stack_store e body.stack 136 4 (by decide) _ _).trans
      (local_stack_store e body.stack 140 4 (by decide) _ _)
  have ws : SavedWords s w.mem :=
    SavedWords.preserve e body.saved (pLocal.trans (poll_frame e placed timeoutP completion))
  have wd : w.flags.df = false := df.trans body.direction
  have wrax : w.regs.rax = completion.register := rfl
  have wSp : w.regs.rsp = s.regs.rsp - 216 := sp.trans body.stack
  have wRbx : w.regs.rbx = s.regs.rdi := rb.trans body.socketPtr
  have wRbp : w.regs.rbp = s.regs.rsi := rp.trans body.deadlinePtr
  have wR12 : w.regs.r12 = s.regs.rdx := r12.trans body.eventPtr
  have wR14 : w.regs.r14 = u.regs.r14 := r14
  let t := {pollStatusAfter w with rip := (if errorFloor.toNat ≤ w.regs.rax.toNat
    then pcAt s.rip ⟨75, by decide⟩ else pcAt s.rip ⟨35, by decide⟩)}
  obtain ⟨rstatus, tm, tg, tl, td, statusWithin⟩ := poll_status_route e wp wl wf
  change t.mem = w.mem at tm
  change t.regs = w.regs at tg
  change t.ms = none at tl
  change t.flags.df = w.flags.df at td
  have tf : Frame s t := by simpa [Frame, tm] using wf
  have tb : BodyState s t := ⟨tl, tf, by rw [tg, wSp], by rw [tg, wRbx], by rw [tg, wRbp],
    by rw [tg, wR12], td.trans wd, by rw [tm]; exact ws⟩
  have status : t.regs.rax = completion.register := by rw [tg, wrax]
  have complete := (rhead.append rPoll).append rstatus
  have setupWithin := poll_setup_within e pc body.live fd body.stack body.socketPtr (n := 8) (by decide)
  have trapWithin : TraceWithin s [.poll p.rip (pollCall p)] :=
    .single (poll_within (parent_fetch_within (length := 2) e pp (by decide))
      (pollArea_of_arguments e placed timeoutP))
  have completeWithin := (setupWithin.append trapWithin).append statusWithin
  by_cases negative : errorFloor.toNat ≤ w.regs.rax.toNat
  · have nativeError : ∃ errno, completion.reply = .failed errno := by
      cases h : completion.reply with
      | timedOut =>
        simp [wrax, PollCompletion.register, h, errorFloor] at negative
      | signaled bits =>
        simp [wrax, PollCompletion.register, h, errorFloor] at negative
      | failed errno => exact ⟨errno, rfl⟩
    obtain ⟨errno, failed⟩ := nativeError
    refine ⟨t, _, pollCall p, complete, tb, ?_, status, by simp [failed], call, by simp [pollSetupTrace], completeWithin⟩
    simp [t, negative, PollResume, failed]
  · have nativeSuccess : completion.reply = .timedOut ∨ ∃ bits, completion.reply = .signaled bits := by
      have allowed := receipt.reply
      cases h : completion.reply with
      | timedOut => exact .inl rfl
      | signaled bits => exact .inr ⟨bits, rfl⟩
      | failed errno =>
        rw [h] at allowed
        have signed := failed_is_negative errno allowed
        have bad : errorFloor.toNat ≤ w.regs.rax.toNat := by
          rw [wrax]
          simpa only [PollCompletion.register, h] using signed
        contradiction

    have atSuccess : t.rip = pcAt s.rip ⟨35, by decide⟩ := by simp [t, negative]
    obtain ⟨rpositive, vp, vm, vg, vl, vd, positiveWithin⟩ := poll_success_route e atSuccess tl tf
    let v := dispatchPollSuccess s t
    change v.mem = t.mem at vm
    change v.regs = {t.regs with r13 := 0} at vg
    change v.ms = none at vl
    change v.flags.df = t.flags.df at vd
    have vf : Frame s v := by simpa [Frame, vm] using tf
    have vb : BodyState s v := ⟨vl, vf, by rw [vg]; exact tb.stack,
      by rw [vg]; exact tb.socketPtr, by rw [vg]; exact tb.deadlinePtr,
      by rw [vg]; exact tb.eventPtr, vd.trans tb.direction, by rw [vm]; exact tb.saved⟩
    have finalStatus : v.regs.rax = completion.register := by rw [vg]; exact status
    have errorCleared : v.regs.r13 = 0 := by rw [vg]
    have pcValue : v.rip = (if completion.register = 0 then
      (if u.regs.r14 = 0 then pcAt s.rip ⟨77, by decide⟩ else pcAt s.rip ⟨40, by decide⟩)
      else pcAt s.rip ⟨46, by decide⟩) := by
      simpa only [status, tg, wR14] using vp
    refine ⟨v, _, pollCall p, complete.append rpositive, vb, ?_, finalStatus, ?_, call, ?_, completeWithin.append positiveWithin⟩
    · rw [pcValue]
      rcases nativeSuccess with timed | ⟨bits, ready⟩
      · simp [PollResume, PollCompletion.register, timed]
      · simp [PollResume, PollCompletion.register, ready]
    · rcases nativeSuccess with timed | ⟨bits, ready⟩
      · simpa only [timed] using errorCleared
      · simpa only [ready] using errorCleared
    · have tailLength : (pollSuccessTrace s t).length ≤ 5 := by
        simp [pollSuccessTrace]
        split <;> simp
      simp only [pollSetupTrace, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil]
      omega

theorem confirm_deadline_and_route {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (pc : u.rip = pcAt s.rip ⟨40, by decide⟩)
    (completion : ClockCompletion) :
    let sampled := Discv5.ShellNow.reference completion.reply
    ∃ v trace, Replay s.rip (continuation s) s.regs.rsp u trace [.clock completion] v ∧
      BodyState s v ∧ v.regs.r13 = u.regs.r13 ∧ trace.length ≤ 23 ∧ TraceWithin s trace ∧
      (if deadline.toBitVec.toNat ≤ sampled.toNat then v.rip = pcAt s.rip ⟨77, by decide⟩
        else v.rip = pcAt s.rip ⟨24, by decide⟩ ∧ v.regs.rdx = 0 ∧ v.regs.r14 = 0) := by
  dsimp only
  obtain ⟨t, ct, rc, tb, tp, tr, err, cb, childWithin⟩ := confirmClock_state e body pc completion
  obtain ⟨rroute, rm, rg, rl, rf, routeWithin⟩ := confirm_clock_route e tp tb.live tb.deadlinePtr tb.frame
  let v := confirmedTarget s t deadline.toBitVec
  change v.mem = t.mem at rm
  change v.regs = t.regs at rg
  change v.ms = none at rl
  change v.flags.df = t.flags.df at rf
  have vf : Frame s v := by simpa [Frame, rm] using tb.frame
  have vb : BodyState s v :=
    ⟨rl, vf, by rw [rg]; exact tb.stack, by rw [rg]; exact tb.socketPtr,
      by rw [rg]; exact tb.deadlinePtr, by rw [rg]; exact tb.eventPtr, rf.trans tb.direction, by rw [rm]; exact tb.saved⟩
  have er : v.regs.r13 = u.regs.r13 := by rw [rg, err]
  by_cases reached : deadline.toBitVec.toNat ≤ (Discv5.ShellNow.reference completion.reply).toNat
  · simp only [if_pos reached]
    refine ⟨v, _, rc.append rroute, vb, er, ?_, childWithin.append routeWithin, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [v, confirmedTarget, tr, if_pos reached]
  · simp only [if_neg reached]
    have again : v.rip = pcAt s.rip ⟨43, by decide⟩ := by simp only [v, confirmedTarget, tr, if_neg reached]
    obtain ⟨rnext, np, nm, ng, nl, nf, nextWithin⟩ := unarmed_poll_setup e again rl vf
    let z := retryPollStart v
    change z.mem = v.mem at nm
    change z.regs = {v.regs with r14 := 0, rdx := 0} at ng
    change z.flags.df = v.flags.df at nf
    have zf : Frame s z := by simpa [Frame, nm] using vf
    refine ⟨z, _, (rc.append rroute).append rnext,
      ⟨nl, zf, by rw [ng]; exact vb.stack, by rw [ng]; exact vb.socketPtr,
        by rw [ng]; exact vb.deadlinePtr, by rw [ng]; exact vb.eventPtr, nf.trans vb.direction, by rw [nm]; exact vb.saved⟩,
      by rw [ng]; exact er, ?_, (childWithin.append routeWithin).append nextWithin, np, by rw [ng], by rw [ng]⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem remaining_exact (deadline now : UInt64) :
    (delta deadline.toBitVec now.toBitVec).toNat = remaining deadline now := by
  unfold delta remaining
  by_cases ahead : now.toNat ≤ deadline.toNat
  · have h : now.toBitVec ≤ deadline.toBitVec := ahead
    have yes : now.toBitVec.toNat ≤ deadline.toBitVec.toNat := ahead
    rw [if_pos yes, BitVec.toNat_sub_of_le h]
    rfl
  · have no : ¬ now.toBitVec.toNat ≤ deadline.toBitVec.toNat := ahead
    rw [if_neg no]
    change 0 = deadline.toNat - now.toNat
    omega

def observedClock (reply : Discv5.ShellNow.Reply) : ClockSample :=
  match reply with
  | .time _ => .sampled (UInt64.ofBitVec (Discv5.ShellNow.reference reply))
  | .error errno _ _ => .failed (UInt32.ofNat errno)

theorem observed_clock_word (reply : Discv5.ShellNow.Reply) :
    (observedClock reply).encoded.toBitVec = Discv5.ShellNow.reference reply := by
  cases reply <;> rfl

theorem read_delta (deadline : UInt64) (reply : Discv5.ShellNow.Reply) :
    (delta deadline.toBitVec (Discv5.ShellNow.reference reply)).toNat =
      remaining deadline (observedClock reply).encoded := by
  rw [← observed_clock_word]
  exact remaining_exact _ _

theorem valid_unarmed_reply {socket : Socket} {c : PollCompletion}
    (receipt : PollReceipt ⟨socket, .infinite⟩ c) :
    c.reply ≠ .timedOut := by
  intro zero
  have ok := receipt.reply
  rw [zero] at ok
  obtain ⟨n, bad⟩ := ok
  cases bad

end Discv5.ShellReceive.X86_64.Linux
