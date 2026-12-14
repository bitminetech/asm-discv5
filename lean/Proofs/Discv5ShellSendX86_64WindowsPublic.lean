import Proofs.Discv5ShellSendX86_64WindowsContract

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)
open Discv5.ShellSend.X86_64.Linux (endpointTag actionShape)

set_option maxRecDepth 4500

structure PublicEq (api peer : APIs) (s u : Cpu) (socket other : Socket)
    (act next : Action) (reply otherReply : Completion) : Prop where
  sendto : api.sendto = peer.sendto
  lastError : api.lastError = peer.lastError
  sendHome : (api.sendVolatile.homeWrites.map fun w => w.1.val) =
    (peer.sendVolatile.homeWrites.map fun w => w.1.val)
  errorHome : (api.errorVolatile.homeWrites.map fun w => w.1.val) =
    (peer.errorVolatile.homeWrites.map fun w => w.1.val)
  code : s.rip = u.rip
  stack : s.regs.rsp = u.regs.rsp
  context : s.regs.rdi = u.regs.rdi
  action : s.regs.rsi = u.regs.rsi
  event : s.regs.rdx = u.regs.rdx
  descriptor : socket.descriptor = other.descriptor
  family : socket.family = other.family
  shape : actionShape act = actionShape next
  error : reply.error = otherReply.error

private theorem child_trace_public {api peer g h table peerTable socket other s u a b p q}
    (left : ScopedEntry api g table socket (.send a p) s)
    (right : ScopedEntry peer h peerTable other (.send b q) u)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (act : s.regs.rsi = u.regs.rsi) (family : socket.family = other.family)
    (tag : endpointTag a = endpointTag b) :
    Discv5.ShellSockaddr.X86_64.nativeTrace .windows (childEntry s) =
      Discv5.ShellSockaddr.X86_64.nativeTrace .windows (childEntry u) := by
  have endpoint (x : UDPEndpoint) (r : Cpu) (enc : Discv5.ShellSockaddr.X86_64.Encoded r x) :
      Discv5.ShellSockaddr.X86_64.tag r = (endpointTag x).toBitVec := by
    cases x <;> exact enc.2.1
  apply Discv5.ShellSockaddr.X86_64.trace_public .windows
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change childPC s.rip = childPC u.rip
    rw [pc]
  · simp only [Discv5.ShellSockaddr.X86_64.input, child_input, act]
  · change sockaddrAddress s = sockaddrAddress u
    simp [sockaddrAddress, localSP, sp]
  · simp only [Discv5.ShellSockaddr.X86_64.family, child_family, left.socketEncoded.2, right.socketEncoded.2, family]
  · rw [endpoint a _ (child_formation left), endpoint b _ (child_formation right), tag]
  · simp only [child_stack, sp]
  · simp only [child_continuation, pc]

private theorem common_traces {s u : Cpu} (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (context : s.regs.rdi = u.regs.rdi) (action : s.regs.rsi = u.regs.rsi) (event : s.regs.rdx = u.regs.rdx) :
    headTrace s = headTrace u ∧ dispatchTrace s = dispatchTrace u ∧
      childSetupTrace s = childSetupTrace u ∧ routeTrace s = routeTrace u ∧
      argumentTrace s = argumentTrace u ∧ storeTrace s = storeTrace u ∧
      replyTestTrace s = replyTestTrace u ∧ returnTailTrace s = returnTailTrace u := by
  have pushes (n : Nat) : pushTrace s n = pushTrace u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pushTrace, ih, ordinaryAt, pc, Discv5.Bucket.X86_64.spillAddress, sp]
  have pops (n : Nat) : popTrace s n = popTrace u n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [popTrace, ih, ordinaryAt, pc, Discv5.Bucket.X86_64.spillAddress, sp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [headTrace, pushes, ordinaryAt, eventTrace, pc, event]
  · simp [dispatchTrace, ordinaryAt, pc, action]
  · simp [childSetupTrace, ordinaryAt, pc, context, sp]
  · simp [routeTrace, ordinaryAt, pc]
  · simp [argumentTrace, argumentPrefixTrace, argumentObservation, ordinaryAt, pc, action, context, localSP, sp]
  · simp [storeTrace, ordinaryAt, pc, event]
  · simp [replyTestTrace, ordinaryAt, pc]
  · simp [returnTailTrace, ordinaryAt, pops, pc, sp]

theorem layout_public {socket other : Socket} {a b : UDPEndpoint}
    (family : socket.family = other.family) (tag : endpointTag a = endpointTag b) :
    (datagramLayout socket a).length = (datagramLayout other b).length := by
  cases a <;> cases b <;> simp only [endpointTag] at tag
  all_goals try contradiction
  all_goals simp [datagramLayout, sockaddr, family, Discv5.ShellSockaddr.encoded]
  all_goals split <;> simp_all
  split <;> simp_all

theorem issued_trace_public {api peer g h table peerTable socket other s u a b p q reply otherReply}
    (left : ScopedEntry api g table socket (.send a p) s)
    (right : ScopedEntry peer h peerTable other (.send b q) u)
    (pub : PublicEq api peer s u socket other (.send a p) (.send b q) reply otherReply) :
    (datagramLayout socket a).length = (datagramLayout other b).length ∧
      destinationTrace s = destinationTrace u ∧
      observedSend api s socket a p = observedSend peer u other b q := by
  have shape := pub.shape
  simp only [actionShape, Prod.mk.injEq, true_and, Option.some.injEq] at shape
  obtain ⟨tag, bytes⟩ := shape
  have length := layout_public pub.family tag
  obtain ⟨head, dispatch, setup, route, args, _, _, _⟩ :=
    common_traces pub.code pub.stack pub.context pub.action pub.event
  have destination : destinationTrace s = destinationTrace u := by
    rw [destinationTrace, destinationTrace, head, dispatch, setup, route,
      child_trace_public left right pub.code pub.stack pub.action pub.family tag]
  refine ⟨length, destination, ?_⟩
  simp [observedSend, sendPrefixTrace, destination, args, importTrace, issuedArguments,
    ordinaryAt, sockaddrAddress, localSP, pub.sendHome, pub.code, pub.stack, pub.sendto, pub.descriptor, pub.action, length, bytes]

private theorem rejected_ne_zero {code : UInt32} (positive : 0 < code.toNat) :
    (Completion.rejected code).error ≠ 0 := by
  intro h
  have eq := congrArg UInt64.toNat h
  have cap := code.toBitVec.isLt
  change code.toNat < 2^32 at cap
  change (BitVec.ofNat 64 code.toNat).toNat = 0 at eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
  omega

theorem expected_public {api peer g h table peerTable socket other s u act next reply otherReply}
    (left : ScopedEntry api g table socket act s)
    (right : ScopedEntry peer h peerTable other next u)
    (ready : Ready socket act reply) (peerReady : Ready other next otherReply)
    (pub : PublicEq api peer s u socket other act next reply otherReply) :
    expectedTrace api s socket act reply = expectedTrace peer u other next otherReply := by
  obtain ⟨head, dispatch, _, _, _, store, replyTest, tail⟩ :=
    common_traces pub.code pub.stack pub.context pub.action pub.event
  have err : lastErrorTrace api s = lastErrorTrace peer u := by
    simp [lastErrorTrace, importTrace, ordinaryAt, pub.code, pub.stack, pub.lastError, pub.errorHome]
  cases act with
  | other kind =>
    cases next with
    | other otherKind => simp [expectedTrace, head, dispatch, store, tail]
    | send endpoint payload => exact (by simpa [actionShape] using pub.shape : False).elim
  | send a p =>
    cases next with
    | other kind => exact (by simpa [actionShape] using pub.shape : False).elim
    | send b q =>
      obtain ⟨length, destination, observed⟩ := issued_trace_public left right pub
      by_cases empty : (datagramLayout other b).length = 0
      · simp [expectedTrace, length, empty, destination, store, tail]
      · have leftSent : (sockaddr .windows socket.family a).length ≠ 0 := length ▸ empty
        have rightSent : (sockaddr .windows other.family b).length ≠ 0 := empty
        simp only [Ready, route, if_neg leftSent] at ready
        simp only [Ready, route, if_neg rightSent] at peerReady
        simp only [expectedTrace, length, if_neg empty]
        cases reply <;> cases otherReply
        · rw [observed, replyTest, tail]
        · exact (rejected_ne_zero peerReady.1 pub.error.symm).elim
        · exact (rejected_ne_zero ready.1 pub.error).elim
        · rw [observed, replyTest, err, store, tail]

end Discv5.ShellSend.X86_64.Windows
