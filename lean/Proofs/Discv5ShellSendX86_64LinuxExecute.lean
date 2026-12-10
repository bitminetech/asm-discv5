import Proofs.Discv5ShellSendX86_64LinuxEvent

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem pushTrace_length (s : Cpu) (n : Nat) : (pushTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pushTrace, ih]

def headTrace (s : Cpu) : List Observation :=
  pushTrace s 6 ++ [ordinaryAt s 10 7] ++ moveTrace s 0 ++ moveTrace s 1 ++
    moveTrace s 2 ++ eventTrace s 0 ++ eventTrace s 1 ++ eventTrace s 2 ++ dispatchTrace s

theorem entry_branch {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) :
    ∃ trace, Replay c s.rip (continuation s) s trace [] (startingBranch s) ∧ trace.length = 16 ∧ trace = headTrace s := by
  obtain ⟨a, allocation, la, ta⟩ := allocate_step e c
  obtain ⟨b, move1, lb, tb⟩ := moveArgs_step e c 0 (by decide)
  obtain ⟨d, move2, ld, td⟩ := moveArgs_step e c 1 (by decide)
  obtain ⟨f, move3, lf, tf⟩ := moveArgs_step e c 2 (by decide)
  obtain ⟨h, event1, lh, th⟩ := afterEvent_step e c 0 (by decide)
  obtain ⟨i, event2, li, ti⟩ := afterEvent_step e c 1 (by decide)
  obtain ⟨j, event3, lj, tj⟩ := afterEvent_step e c 2 (by decide)
  obtain ⟨k, branch, lk, tk⟩ := kind_step e c
  have output := event1.append (event2.append (event3.append branch))
  have start := pushes e c 6 (by decide)
  have alloc : moveArgs s 0 = allocate s := by simp [moveArgs, allocate]
  have initialized : afterEvent s 0 = moveArgs s 3 := by simp [afterEvent, moveArgs, allocate, afterPush,
    eventMemory, linuxOffsets]
  rw [alloc] at move1
  rw [initialized] at output
  have m := start.append (allocation.append (move1.append (move2.append (move3.append output))))
  refine ⟨_, m, by simp [pushTrace_length, la, lb, ld, lf, lh, li, lj, lk], ?_⟩
  simp [headTrace, ta, tb, td, tf, th, ti, tj, tk, List.append_assoc]

theorem initial_prepared {g : Grants} {table socket action s} (e : Entry g table socket action s) :
    Prepared s (startingBranch s) :=
  ⟨e.live, afterEvent_frame e 3 (by decide), rfl, rfl, rfl, rfl⟩

theorem child_step {g : Grants} {table socket endpoint payload s v trace}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) trace v) :
    Replay c s.rip (continuation s) (childEntry s) (trace.map Observation.child) [] v := by
  refine List.append_nil (trace.map Observation.child) ▸
    (.child (s := childEntry s) rfl ?_ run (.done v))
  intro h
  apply e.returnOutside.2
  rw [← h]
  exact ⟨Nat.le_refl _, by change (childBase s.rip).toNat < (childBase s.rip).toNat + 135; omega⟩

theorem local_exit {g : Grants} {table socket action s v}
    (e : Entry g table socket action s) (c : SendCompletion) (prep : Prepared s v)
    (saved : Saved s v) (pc : v.rip = pcAt s.rip ⟨36, by decide⟩)
    (canonical : encodeEvent s v {}) :
    ∃ trace t, Replay c s.rip (continuation s) v trace [] t ∧ trace.length = 10 ∧ trace = storeErrorTrace s ++ tailTrace s ∧
      Returned s t ∧ encodeEvent s t {error := UInt64.ofBitVec v.regs.r13} := by
  obtain ⟨⟨a, store, al, ae⟩, prep', saved', after⟩ := write_error_step e c prep saved pc
  obtain ⟨b, t, tail, bl, be, same, returns⟩ := epilogue e c prep' saved' after
  exact ⟨_, t, store.append tail, by simp [al, bl], by rw [ae, be], returns,
    event_copy _ same (write_error_field e canonical)⟩

theorem finish_reply {g : Grants} {table socket action request s v}
    (e : Entry g table socket action s) (c : SendCompletion) (prep : Prepared s v)
    (saved : Saved s v) (encoded : encodeEvent s v {})
    (valid : c.reply.Valid .linux request) (cap : request.payload.length ≤ 1280) :
    let u := completeSend c (syscallSetup s v 7)
    ∃ trace t, Replay c s.rip (continuation s) u trace [] t ∧ trace.length ≤ 14 ∧ trace = nativeReplyTrace s c.reply ∧
      Returned s t ∧ encodeEvent s t {error := c.reply.error} := by
  let u := completeSend c (syscallSetup s v 7)
  let w := replyBranch c u
  obtain ⟨uPrep, uPC⟩ := syscall_resume c prep
  obtain ⟨head, branch, steps, headEq⟩ := reply_branch_step (s := s) (u := u) e c uPrep valid cap rfl uPC
  have uAt : u.rip = pcAt s.rip ⟨31, by decide⟩ := uPC
  have p : Prepared s w := ⟨prep.live, prep.frame, prep.stack, prep.context, prep.action, prep.event⟩
  have sw : Saved s w := saved
  have enc : encodeEvent s w {} := encoded
  cases hc : c.reply with
  | accepted count =>
    have wPC : w.rip = pcAt s.rip ⟨33, by decide⟩ := by
      change (replyBranch c u).rip = _
      simp [replyBranch, compareStatus, hc, replyError, uAt, Cpu.setRip, pcAt, linuxOffsets, BitVec.add_assoc]
    obtain ⟨⟨a, plus, al, ae⟩, plusPC⟩ := reply_success_step e c p wPC
    have post := reply_positive_prepared p
    have savedPlus : Saved s (positiveReply w) := by
      intro i fit
      rw [reply_positive_mem]
      exact sw i fit
    obtain ⟨b, t, tail, bl, be, same, returns⟩ :=
      epilogue (s := s) (v := positiveReply w) e c post savedPlus plusPC
    have sameMemory : t.mem = w.mem := same.trans (reply_positive_mem w)
    have ev : encodeEvent s t {} := event_copy {} sameMemory enc
    exact ⟨_, t, branch.append (plus.append tail), by simp [steps, al, bl],
      by simp [headEq, ae, be, nativeReplyTrace, hc, List.append_assoc], returns,
      by simpa [hc, Completion.error] using ev⟩
  | rejected errno =>
    have wPC : w.rip = pcAt s.rip ⟨34, by decide⟩ := by
      change (replyBranch c u).rip = _
      simp [replyBranch, compareStatus, hc, replyError, uAt, Cpu.setRip, pcAt, linuxOffsets, BitVec.add_assoc]
    obtain ⟨⟨a, neg, al, ae⟩, negPC, value⟩ := reply_error_step e c p wPC
    have post := reply_negative_prepared p
    have savedNeg : Saved s (negativeReply w) := by
      intro i fit
      rw [reply_negative_mem]
      exact sw i fit
    have eventNeg := event_copy {} (reply_negative_mem w) enc
    obtain ⟨b, t, tail, bl, be, returns, ev⟩ :=
      local_exit (s := s) (v := negativeReply w) e c post savedNeg negPC eventNeg
    have err : UInt64.ofBitVec (negativeReply w).regs.r13 = c.reply.error := by
      rw [value]
      change UInt64.ofBitVec (-replyRegister c.reply) = c.reply.error
      rw [hc, negate_rejected]
    refine ⟨_, t, branch.append (neg.append tail), by simp [steps, al, bl],
      by simp [headEq, ae, be, nativeReplyTrace, hc, List.append_assoc], returns, ?_⟩
    simpa only [err, hc] using ev

def childTracePrefix (s : Cpu) (events : List Discv5.Action.X86_64.Access) : List Observation :=
  headTrace s ++ callTrace s ++ events.map Observation.child ++ destinationTrace s

def localTrace (s : Cpu) : List Observation := storeErrorTrace s ++ tailTrace s

def issuedTrace (s : Cpu) (socket : Socket) (payloadLength sockaddrLength : Nat)
    (reply : Completion) : List Observation :=
  (List.range 7).flatMap (syscallSetupTrace s) ++
    [syscallTrace s socket payloadLength sockaddrLength] ++ nativeReplyTrace s reply

def TraceForm (s : Cpu) (socket : Socket) (action : Action) (c : SendCompletion)
    (trace : List Observation) : Prop :=
  match action with
  | .other _ => trace = headTrace s ++ localTrace s
  | .send endpoint payload => ∃ u events,
    Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) events u ∧
    trace = childTracePrefix s events ++
      (if (datagramLayout socket endpoint).length = 0 then localTrace s
       else issuedTrace s socket payload.length (datagramLayout socket endpoint).length c.reply)

def publicEvent (socket : Socket) (action : Action) (c : SendCompletion) : SentEvent :=
  match action with
  | .other _ => {error := invalidArgument .linux}
  | .send endpoint _ =>
    if (datagramLayout socket endpoint).length = 0 then {error := unsupportedFamily .linux}
    else {error := c.reply.error}

structure Execution (c : SendCompletion) (s t : Cpu) (trace : List Observation)
    (effects : List SendEffect) (socket : Socket) (action : Action) : Prop where
  finished : Finished c s t trace effects
  budget : trace.length ≤ 72
  returned : Returned s t
  form : TraceForm s socket action c trace
  reference : encodeEvent s t (publicEvent socket action c) ∧
    Result .linux socket action (UInt64.ofBitVec t.regs.rax) (publicEvent socket action c) (accounted socket effects)

theorem execute {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) (ready : EnvironmentReady socket action c) :
    ∃ t trace effects, Execution c s t trace effects socket action := by
  obtain ⟨head, before, stops, headEq⟩ := entry_branch e c
  cases action with
  | other kind =>
    have actionValue : actionKind s = kind.toBitVec := e.actionEncoding
    have other : kind.toBitVec ≠ 1#64 := by
      intro h
      have invalid : kind ≠ 1 := e.checkedAction
      apply invalid
      exact UInt64.toBitVec_inj.mp h
    have skip : (startingBranch s).rip = pcAt s.rip ⟨36, by decide⟩ := by
      simp [startingBranch, Cpu.setRip, actionValue, other]
      rfl
    obtain ⟨tail, t, returns, length, tailEq, out, event⟩ := local_exit e c (initial_prepared e)
      (event_saved e 3 (by decide)) skip (event_initialized s)
    refine ⟨t, head ++ tail, [], ⟨⟨before.append returns, out.rip⟩, ?_, out, ?_, ?_⟩⟩
    · simp [stops, length]
    · simp only [TraceForm, localTrace, headEq, tailEq]
    · refine ⟨event, ?_⟩
      rw [out.result]
      exact .rejected rfl
  | send endpoint payload =>
    obtain ⟨prepTrace, call, lp, callEq⟩ := call_setup e c
    obtain ⟨v, childTrace, childDone, childCost, _, _, _, _⟩ := checked_child e
    have childReplay := child_step e c childDone
    obtain ⟨prep, pc⟩ := child_prepared e childDone
    have saved := child_saved e childDone
    have initialized := event_from_child e childDone
    obtain ⟨len, destination⟩ := child_layout e childDone
    obtain ⟨selectionTrace, select, ls, selectEq⟩ := destination_step e c prep pc
    have selected : Prepared s (routeDestination v) :=
      ⟨prep.live, prep.frame, prep.stack, prep.context, prep.action, prep.event⟩
    have lead := before.append (call.append (childReplay.append select))
    by_cases rejected : (datagramLayout socket endpoint).length = 0
    · have unsupported : v.regs.rax = 0#64 := len.trans (by rw [rejected])
      have skip : (routeDestination v).rip = pcAt s.rip ⟨36, by decide⟩ := by
        simp [routeDestination, testDestination, setFamilyError, pc, unsupported, Cpu.setRip, BitVec.add_assoc]
        rfl
      obtain ⟨tail, t, returns, length, tailEq, out, event⟩ := local_exit e c selected saved skip initialized
      refine ⟨t, _, [], ⟨⟨lead.append returns, out.rip⟩, ?_, out, ?_, ?_⟩⟩
      · simp [stops, lp, ls, length]
        omega
      · refine ⟨v, childTrace, childDone, ?_⟩
        simp [childTracePrefix, localTrace, headEq, callEq, selectEq, tailEq, rejected, List.append_assoc]
      · refine ⟨by simpa only [publicEvent, rejected, if_true] using event, ?_⟩
        rw [out.result]
        exact .rejected (by simp [route, show (Discv5.ShellSockaddr.sockaddr .linux socket.family endpoint).length = 0 from rejected,
          unsupportedFamily, publicEvent, rejected, routeDestination,
          testDestination, setFamilyError, Cpu.setRip])
    · have nonzero : v.regs.rax ≠ 0#64 := by
        rcases sockaddr_length_cases socket endpoint with zero | sixteen | twentyEight
        · exact False.elim (rejected zero)
        · rw [len, sixteen]
          decide
        · rw [len, twentyEight]
          decide
      let request : Request := ⟨socket.descriptor, socket.identity,
        (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
      have issued : route .linux socket (.send endpoint payload) = .issue request := by
        simp [route, show (Discv5.ShellSockaddr.sockaddr .linux socket.family endpoint).length ≠ 0 from rejected,
          request, datagramLayout]
      have valid := ready request issued
      obtain ⟨argsTrace, argsSetup, argsLen, argsEq⟩ := syscall_setup e c prep pc nonzero 7 (by decide)
      have syscall := syscall_step e c prep
      obtain ⟨tail, t, returns, endCost, tailEq, out, event⟩ := finish_reply e c prep saved initialized valid e.checkedAction.2
      refine ⟨t, _, _, ⟨⟨lead.append (argsSetup.append (syscall.append returns)), out.rip⟩, ?_, out, ?_, ?_⟩⟩
      · simp [stops, lp, ls, argsLen]
        omega
      · refine ⟨v, childTrace, childDone, ?_⟩
        have callArgs := send_arguments e len
        simp [childTracePrefix, issuedTrace, syscallTrace, headEq, callEq, selectEq, argsEq, tailEq,
          rejected, List.append_assoc, callArgs]
        rfl
      · refine ⟨by simpa only [publicEvent, if_neg rejected] using event, ?_⟩
        have observed := send_transfer e c prep len destination
        rw [out.result]
        change Result .linux socket (.send endpoint payload) 0 (publicEvent socket (.send endpoint payload) c)
          (accounted socket [transferred c (syscallSetup s v 7)])
        rw [observed]
        simpa only [publicEvent, if_neg rejected] using (Result.os issued valid)

end Discv5.ShellSend.X86_64.Linux
