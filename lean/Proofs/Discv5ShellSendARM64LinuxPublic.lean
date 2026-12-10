import Proofs.Discv5ShellSendARM64LinuxContract

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem childTag {table socket dest payload s} (entry : Entry table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.tag (atChild s) = endpointTag dest := by
  have enc := childEncoding entry
  cases dest <;> exact enc.2.1

private theorem childFamily {table socket dest payload s} (entry : Entry table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.family (atChild s) = socket.family.toBitVec :=
  (contextWord entry (childFrame entry) 8 (by decide)).trans entry.socketEncoding.2

theorem layoutLengthPublic {family other : UInt64} {a b : UDPEndpoint}
    (socket : family = other) (tag : endpointTag a = endpointTag b) :
    (sockaddr .linux family a).length = (sockaddr .linux other b).length := by
  subst other
  cases a <;> cases b
  · by_cases four : (family == 4) = true <;> by_cases six : (family == 6) = true <;>
      simp [sockaddr, four, six, Discv5.ShellSockaddr.encoded]
  · exact (show (4#64) ≠ 6#64 by decide) tag |>.elim
  · exact (show (6#64) ≠ 4#64 by decide) tag |>.elim
  · by_cases six : (family == 6) = true <;> simp [sockaddr, six, Discv5.ShellSockaddr.encoded]

private theorem rejectedErrorNonzero (errno : UInt32) (positive : 0 < errno.toNat) :
    (Completion.rejected errno).error ≠ 0 := by
  intro h
  have n := congrArg UInt64.toNat h
  change (BitVec.ofNat 64 errno.toNat).toNat = 0 at n
  rw [BitVec.toNat_ofNat] at n
  have cap := errno.toBitVec.isLt
  change errno.toNat < 2 ^ 32 at cap
  rw [Nat.mod_eq_of_lt (by omega : errno.toNat < 2 ^ 64)] at n
  omega

private theorem callerTracePublic {s u : State} {socket other act next c d}
    (equal : PublicEq s u socket other act next c d) : callerTrace s = callerTrace u := by
  have frame : (frame s).base = (frame u).base := congrArg (· - 192#64) equal.stack
  simp only [callerTrace, setupTrace, saveTrace, preambleTrace, equal.code, equal.actionPointer, equal.event, frame]

private theorem epilogueTracePublic {s u : State} {socket other act next c d}
    (equal : PublicEq s u socket other act next c d) : epilogueTrace s = epilogueTrace u := by
  have frame : (frame s).base = (frame u).base := congrArg (· - 192#64) equal.stack
  simp only [epilogueTrace, equal.code, frame]

theorem tracePublic {table replacement socket other act next c d s u}
    (left : Entry table socket act s) (right : Entry replacement other next u)
    (os : EnvironmentReady socket act c) (os' : EnvironmentReady other next d)
    (equal : PublicEq s u socket other act next c d) :
    expectedTrace socket act c s = expectedTrace other next d u := by
  have p := callerTracePublic equal
  have tail := epilogueTracePublic equal
  have store : eventWriteTrace s = eventWriteTrace u := by simp only [eventWriteTrace, equal.code, equal.event]
  cases act with
  | other kind =>
    cases next with
    | other next => simp only [expectedTrace, p, store, tail]
    | send dest payload =>
      have impossible := congrArg Prod.snd equal.shape
      cases impossible
  | send dest payload =>
    cases next with
    | other kind =>
      have impossible := congrArg Prod.snd equal.shape
      cases impossible
    | send dest' bytes =>
      have obs : some (endpointTag dest, payload.length) = some (endpointTag dest', bytes.length) :=
        congrArg Prod.snd equal.shape
      have shape := Option.some.inj obs
      have tagEq := congrArg Prod.fst shape
      have sizeEq : payload.length = bytes.length := congrArg Prod.snd shape
      have lengthEq := layoutLengthPublic equal.family tagEq
      have child : Discv5.ShellSockaddr.ARM64.SamePublic (atChild s) (atChild u) := by
        refine ⟨congrArg childBase equal.code, congrArg (· + 16#64) equal.actionPointer, ?_, ?_, ?_,
          congrArg childReturn equal.code⟩
        · exact congrArg (fun sp : Address => sp - 192#64 + 64#64) equal.stack
        · exact (childFamily left).trans ((congrArg UInt64.toBitVec equal.family).trans (childFamily right).symm)
        · exact (childTag left).trans (tagEq.trans (childTag right).symm)
      have childTrace := Discv5.ShellSockaddr.ARM64.Linux.trace_public child
      have pre : throughChild s (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s)) =
          throughChild u (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild u)) := by
        simp only [throughChild, p, childCallTrace, familyCheckTrace, equal.code, equal.context, childTrace]
      by_cases none : (sockaddr .linux socket.family dest).length = 0
      · have none' := lengthEq.symm.trans none
        simp only [expectedTrace, if_pos none, if_pos none', pre, store, tail]
      · have some' : (sockaddr .linux other.family dest').length ≠ 0 := fun h => none (lengthEq.trans h)
        have base : (frame s).base = (frame u).base := congrArg (· - 192#64) equal.stack
        have call : callTrace socket s payload.length (sockaddr .linux socket.family dest).length =
            callTrace other u bytes.length (sockaddr .linux other.family dest').length := by
          simp only [callTrace, syscallSetupTrace, nativeCall, sockaddrAddress, equal.code, equal.actionPointer,
            equal.context, equal.descriptor, sizeEq, lengthEq, base]
        simp only [expectedTrace, if_neg none, if_neg some', issuedTrace, pre, call, tail]
        cases c <;> cases d <;> try simp only [acceptedTrace, failedTrace, equal.code, store]
        · have good := os' _ (routeIssue some')
          exact (rejectedErrorNonzero _ good.1 equal.error.symm).elim
        · have good := os _ (routeIssue none)
          exact (rejectedErrorNonzero _ good.1 equal.error).elim


theorem eventPublic {s u socket other act next c d}
    (equal : PublicEq s u socket other act next c d) :
    publishedEvent socket act c = publishedEvent other next d := by
  cases act with
  | other kind =>
    cases next with
    | other k => rfl
    | send dest payload => cases congrArg Prod.snd equal.shape
  | send dest payload =>
    cases next with
    | other k => cases congrArg Prod.snd equal.shape
    | send dest' bytes =>
      have obs : some (endpointTag dest, payload.length) = some (endpointTag dest', bytes.length) :=
        congrArg Prod.snd equal.shape
      have tag : endpointTag dest = endpointTag dest' := congrArg Prod.fst (Option.some.inj obs)
      have lengthEq := layoutLengthPublic equal.family tag
      simp only [publishedEvent, lengthEq, equal.error]

end Discv5.ShellSend.ARM64.Linux
