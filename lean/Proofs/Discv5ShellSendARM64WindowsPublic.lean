import Proofs.Discv5ShellSendARM64WindowsContract

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem childTag {sendAPI errorAPI table socket dest payload s} (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.tag (atChild s) = endpointTag dest := by
  have enc := childEncoding entry
  cases dest <;> exact enc.2.1

private theorem childFamily {sendAPI errorAPI table socket dest payload s} (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.family (atChild s) = socket.family.toBitVec :=
  (contextWord entry (childFrame entry) 8 (by decide)).trans entry.socketEncoding.2

theorem layoutLengthPublic {family other : UInt64} {a b : UDPEndpoint}
    (socket : family = other) (tag : endpointTag a = endpointTag b) :
    (sockaddr .windows family a).length = (sockaddr .windows other b).length := by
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
  have saves : savesBase s = savesBase u := congrArg (· - 64#64) equal.stack
  simp only [callerTrace, setupTrace, saveTrace, reserveTrace, preambleTrace, equal.code, equal.actionPointer, equal.event, saves]

private theorem epilogueTracePublic {s u : State} {socket other act next c d}
    (equal : PublicEq s u socket other act next c d) : epilogueTrace s = epilogueTrace u := by
  have saves : savesBase s = savesBase u := congrArg (· - 64#64) equal.stack
  simp only [epilogueTrace, restoreTrace, equal.code, saves]

theorem tracePublic {sendAPI errorAPI table replacement socket other act next c d s u}
    (left : Entry sendAPI errorAPI table socket act s) (right : Entry sendAPI errorAPI replacement other next u)
    (os : c.Ready socket act) (os' : d.Ready other next)
    (equal : PublicEq s u socket other act next c d) :
    expectedTrace sendAPI errorAPI socket act c.completion s = expectedTrace sendAPI errorAPI other next d.completion u := by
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
        · exact congrArg (fun sp : Address => sp - 192#64) equal.stack
        · exact (childFamily left).trans ((congrArg UInt64.toBitVec equal.family).trans (childFamily right).symm)
        · exact (childTag left).trans (tagEq.trans (childTag right).symm)
      have childTrace := Discv5.ShellSockaddr.ARM64.Linux.trace_public child
      have pre : throughChild s (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild s)) =
          throughChild u (Discv5.ShellSockaddr.ARM64.Linux.nativeTrace (atChild u)) := by
        simp only [throughChild, p, childCallTrace, familyCheckTrace, equal.code, equal.context, childTrace]
      by_cases none : (sockaddr .windows socket.family dest).length = 0
      · have none' := lengthEq.symm.trans none
        simp only [expectedTrace, if_pos none, if_pos none', pre, store, tail]
      · have some' : (sockaddr .windows other.family dest').length ≠ 0 := fun h => none (lengthEq.trans h)
        have base : (frame s).base = (frame u).base := congrArg (· - 192#64) equal.stack
        have call : (effect socket dest payload s c.completion).call =
            (effect other dest' bytes u d.completion).call := by
          simp only [effect, nativeCall, sockaddrAddress, equal.actionPointer, equal.descriptor, sizeEq, lengthEq, base]
        have setup : sendSetupTrace s = sendSetupTrace u := by
          simp only [sendSetupTrace, equal.code, equal.context, equal.actionPointer]
        have boundary : callTrace s sendAPI (effect socket dest payload s c.completion).call =
            callTrace u sendAPI (effect other dest' bytes u d.completion).call := by
          simp only [callTrace, equal.code, call]
        have error : errorTrace s errorAPI = errorTrace u errorAPI := by simp only [errorTrace, equal.code]
        simp only [expectedTrace, if_neg none, if_neg some', issueTrace, pre, setup, boundary, equal.code, tail]
        have ce := equal.error
        have ready := os _ (routeIssue none)
        have ready' := os' _ (routeIssue some')
        cases hc : c.completion <;> cases hd : d.completion <;>
          rw [hc, hd] at ce <;> rw [hc] at ready <;> rw [hd] at ready' <;>
          simp only [error, store]
        · exact (rejectedErrorNonzero _ ready'.1 ce.symm).elim
        · exact (rejectedErrorNonzero _ ready.1 ce).elim



theorem eventPublic {s u socket other act next c d}
    (equal : PublicEq s u socket other act next c d) :
    publishedEvent socket act c.completion = publishedEvent other next d.completion := by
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

end Discv5.ShellSend.ARM64.Windows
