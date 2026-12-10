import Proofs.Discv5ShellSendX86_64LinuxPermissions

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem complete {g : Grants} {table socket action c s t trace effects}
    (e : Entry g table socket action s) (ready : EnvironmentReady socket action c)
    (run : Finished c s t trace effects) : Execution c s t trace effects socket action := by
  obtain ⟨u, other, next, facts⟩ := execute e c ready
  obtain ⟨rfl, rfl, rfl⟩ := facts.finished.unique run
  exact facts

theorem Replay.calls {c base stop s t trace effects} (run : Replay c base stop s trace effects t) :
    sentCalls trace = effects.map SendEffect.call := by
  have childSilent (events : List Discv5.Action.X86_64.Access) :
      sentCalls (events.map Observation.child) = [] := by
    induction events with
    | nil => rfl
    | cons a tail ih => exact ih
  induction run with
  | done => rfl
  | ordinary _ _ _ _ _ _ _ _ _ ih => exact ih
  | child _ _ reached tail ih =>
    unfold sentCalls at *
    rw [List.filterMap_append, childSilent, List.nil_append, ih]
  | syscall _ _ _ _ _ _ ih =>
    change _ :: sentCalls _ = _ :: List.map SendEffect.call _
    rw [ih]
    rfl

theorem delivered {g : Grants} {table socket action c s t trace effects}
    (e : Entry g table socket action s) (facts : Execution c s t trace effects socket action) :
    Delivered table socket action trace effects := by
  have result := facts.reference.2
  refine ⟨facts.finished.1.calls, ?_⟩
  cases decision : route .linux socket action with
  | rejected event =>
    have empty := (rejected_result decision result).2.2
    have nativeEmpty : effects = [] := by
      cases effects with
      | nil => rfl
      | cons effect tail => cases empty
    exact ⟨nativeEmpty, e.owns, rfl⟩
  | issue request =>
    obtain ⟨completion, valid, _, _, transfers⟩ := issued_result decision result
    have address : request.descriptor = socket.descriptor ∧ request.identity = socket.identity := by
      cases action with
      | other kind => cases decision
      | send endpoint payload =>
        by_cases zero : (sockaddr .linux socket.family endpoint).length = 0
        · simp [route, zero] at decision
        · simp only [route, zero, if_false] at decision
          have eq := Decision.issue.inj decision
          subst request
          exact ⟨rfl, rfl⟩
    exact ⟨completion, transfers, .issue e.owns address.1 address.2, .complete e.owns valid, rfl⟩

theorem Delivered.peer {table socket action trace effects fd replacement}
    (done : Delivered table socket action trace effects) (p : PeerMayReplace socket fd) :
    Delivered (replace table fd replacement) socket action trace effects := by
  refine ⟨done.1, ?_⟩
  have accounted := done.2
  cases decision : route .linux socket action with
  | rejected event =>
    rw [decision] at accounted
    exact ⟨accounted.1, peer_preserves_ownership accounted.2.1 p, accounted.2.2⟩
  | issue request =>
    rw [decision] at accounted
    obtain ⟨completion, call, issued, completed, pending⟩ := accounted
    exact ⟨completion, call, native_send_peer issued p, native_send_peer completed p, pending⟩

theorem layout_public {socket other : Socket} {a b : UDPEndpoint}
    (family : socket.family = other.family) (tag : endpointTag a = endpointTag b) :
    (datagramLayout socket a).length = (datagramLayout other b).length := by
  cases a <;> cases b <;> simp only [endpointTag] at tag
  all_goals try contradiction
  all_goals simp [datagramLayout, sockaddr, family, Discv5.ShellSockaddr.encoded]
  all_goals split <;> simp_all
  split <;> simp_all

theorem nativeReplyTrace_public {s : Cpu} {a b : Completion} {p q : Request}
    (ha : a.Valid .linux p) (hb : b.Valid .linux q) (same : a.error = b.error) :
    nativeReplyTrace s a = nativeReplyTrace s b := by
  have nz (e : UInt32) (positive : 0 < e.toNat) : UInt64.ofNat e.toNat ≠ 0 := by
    intro h
    have n := congrArg UInt64.toNat h
    have lim : e.toNat < 2^32 := e.toBitVec.isLt
    have enough : e.toNat < 2^64 := by omega
    change e.toNat % 2^64 = 0 at n
    rw [Nat.mod_eq_of_lt enough] at n
    omega
  cases a <;> cases b
  · rfl
  · exact False.elim (nz _ hb.1 same.symm)
  · exact False.elim (nz _ ha.1 same)
  · rfl

theorem public_head {s u : Cpu} (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (act : s.regs.rsi = u.regs.rsi) (evt : s.regs.rdx = u.regs.rdx) : headTrace s = headTrace u := by
  have pushed (n : Nat) : pushTrace s n = pushTrace u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pushTrace, ih, pushEvent, pc, Discv5.Bucket.X86_64.spillAddress, sp]
  simp [headTrace, pushed, moveTrace, eventTrace, ordinaryAt, dispatchTrace, pc, act, evt]

theorem public_local {s u : Cpu} (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (evt : s.regs.rdx = u.regs.rdx) : localTrace s = localTrace u := by
  simp [localTrace, tailTrace, afterStatusTrace, popTraceExpected, returnTrace, storeErrorTrace,
    plain, ordinaryAt, Discv5.Bucket.X86_64.spillAddress, pc, sp, evt]

theorem issued_route {socket : Socket} {endpoint : UDPEndpoint} {payload : List UInt8}
    (nonzero : (datagramLayout socket endpoint).length ≠ 0) :
    ∃ request, route .linux socket (.send endpoint payload) = .issue request := by
  let layout := datagramLayout socket endpoint
  exact ⟨⟨socket.descriptor, socket.identity, (List.range layout.length).map layout.byte, payload⟩,
    by simp only [route, if_neg (show (sockaddr .linux socket.family endpoint).length ≠ 0 from nonzero)]; rfl⟩

theorem public_child {g h : Grants} {table otherTable socket other a b p q s u v w events evs}
    (left : Entry g table socket (.send a p) s) (right : Entry h otherTable other (.send b q) u)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (act : s.regs.rsi = u.regs.rsi)
    (family : socket.family = other.family) (tag : endpointTag a = endpointTag b)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81) (childEntry s) events v)
    (again : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase u.rip) (u.rip + 81) (childEntry u) evs w) :
    events = evs := by
  have source (e : UDPEndpoint) (r : Cpu) (valid : Discv5.ShellSockaddr.X86_64.Encoded r e) :
      Discv5.ShellSockaddr.X86_64.tag r = (endpointTag e).toBitVec := by
    cases e <;> exact valid.2.1
  have same : Discv5.ShellSockaddr.X86_64.SamePublic (childEntry s) (childEntry u) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [child_site, pc]
    · simp only [Discv5.ShellSockaddr.X86_64.input, child_input, act]
    · simp only [Discv5.ShellSockaddr.X86_64.output, child_pointer, sockaddrAddress, sp]
    · simp only [Discv5.ShellSockaddr.X86_64.family, child_family, left.socketEncoding.2, right.socketEncoding.2, family]
    · rw [source a _ (child_formation left), source b _ (child_formation right), tag]
    · simp only [child_stack, sp]
    · simp only [child_continuation, pc]
  rw [← child_continuation] at run again
  exact ((Discv5.ShellSockaddr.X86_64.complete (sockaddr_checks left) run).traceEq.trans
    (Discv5.ShellSockaddr.X86_64.trace_public .linux same)).trans (Discv5.ShellSockaddr.X86_64.complete (sockaddr_checks right) again).traceEq.symm

theorem reply_trace_state {s u : Cpu} (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (evt : s.regs.rdx = u.regs.rdx) (r : Completion) :
    nativeReplyTrace s r = nativeReplyTrace u r := by
  cases r <;> simp [nativeReplyTrace, replyCheckTrace, replySuccessTrace, replyErrorTrace,
    tailTrace, afterStatusTrace, popTraceExpected, returnTrace, storeErrorTrace, plain, ordinaryAt,
    Discv5.Bucket.X86_64.spillAddress, pc, sp, evt]

theorem public_trace {g h : Grants} {table nextTable socket other action next c d s u trace evs}
    (left : Entry g table socket action s) (right : Entry h nextTable other next u)
    (ready : EnvironmentReady socket action c) (readyNext : EnvironmentReady other next d)
    (pub : PublicEq s u socket other action next c d)
    (traceLeft : TraceForm s socket action c trace) (traceRight : TraceForm u other next d evs) :
    trace = evs := by
  obtain ⟨pc, sp, ctx, act, evt, _, descriptor, family, shape, err⟩ := pub
  have head := public_head pc sp act evt
  have tail := public_local pc sp evt
  cases action with
  | other kind =>
    cases next with
    | other nextKind =>
      rw [show trace = headTrace s ++ localTrace s from traceLeft,
        show evs = headTrace u ++ localTrace u from traceRight, head, tail]
    | send endpoint payload => simp [actionShape] at shape
  | send a p =>
    cases next with
    | other kind => simp [actionShape] at shape
    | send b q =>
      have tags : endpointTag a = endpointTag b := (by simpa only [actionShape, Prod.mk.injEq, true_and, Option.some.injEq] using shape : endpointTag a = endpointTag b ∧ p.length = q.length).1
      have lengths : p.length = q.length := (by simpa only [actionShape, Prod.mk.injEq, true_and, Option.some.injEq] using shape : endpointTag a = endpointTag b ∧ p.length = q.length).2
      have layout := layout_public family tags
      obtain ⟨v, leftEvents, run, tr⟩ := traceLeft
      obtain ⟨w, rightEvents, again, ev⟩ := traceRight
      have child := public_child left right pc sp act family tags run again
      have lead : childTracePrefix s leftEvents = childTracePrefix u rightEvents := by
        simp [childTracePrefix, head, child, callTrace, destinationTrace, plain, ordinaryAt, pc, sp, ctx]
      rw [tr, ev, lead]
      by_cases zero : (datagramLayout socket a).length = 0
      · simp [zero, ← layout, tail]
      · obtain ⟨r, current⟩ := issued_route (payload := p) zero
        obtain ⟨z, proposed⟩ := issued_route (payload := q) (layout ▸ zero)
        have branch := nativeReplyTrace_public (s := s) (ready r current) (readyNext z proposed) err
        simp only [if_neg (layout ▸ zero), issuedTrace, lengths, layout, branch,
          reply_trace_state pc sp evt d.reply]
        have setup (k : Nat) : syscallSetupTrace s k = syscallSetupTrace u k := by
          unfold syscallSetupTrace
          split <;> simp [ordinaryAt, pc, ctx, act]
        simp [funext setup, syscallTrace, sockaddrAddress, descriptor, pc, act, sp]

theorem event_public {s u socket other action next c d} (pub : PublicEq s u socket other action next c d) :
    publicEvent socket action c = publicEvent other next d := by
  obtain ⟨_, _, _, _, _, _, _, family, shape, err⟩ := pub
  cases action <;> cases next <;> simp [actionShape] at shape
  · rfl
  · rw [publicEvent, publicEvent, layout_public family shape.1, err]

end Discv5.ShellSend.X86_64.Linux
