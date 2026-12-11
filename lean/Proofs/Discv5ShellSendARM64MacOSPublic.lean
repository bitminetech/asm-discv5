import Proofs.Discv5ShellSendARM64MacOSDeterminism

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)

set_option maxRecDepth 6500

def endpointTag : UDPEndpoint → Address
  | .ipv4 .. => 4#64
  | .ipv6 .. => 6#64

def actionShape : Action → UInt64 × Option (Address × Nat)
  | .other kind => (kind, none)
  | .send dest payload => (1, some (endpointTag dest, payload.length))

structure PublicEq (loader peer : Loader) (s u : State) (socket other : Socket) (action next : Action)
    (c d : Completion) : Prop where
  loader : loader = peer
  code : s.pc = u.pc
  stack : s.sp = u.sp
  context : context s = context u
  event : eventStorage s = eventStorage u
  actionPointer : s.readReg64 .x1 = u.readReg64 .x1
  descriptor : socket.descriptor = other.descriptor
  family : socket.family = other.family
  shape : actionShape action = actionShape next
  error : c.error = d.error

theorem layoutLengthPublic {family other : UInt64} {a b : UDPEndpoint}
    (socket : family = other) (tag : endpointTag a = endpointTag b) :
    (sockaddr .macos family a).length = (sockaddr .macos other b).length := by
  subst other
  cases a <;> cases b
  · by_cases four : (family == 4) = true <;> by_cases six : (family == 6) = true <;>
      simp [sockaddr, four, six, Discv5.ShellSockaddr.encoded]
  · exact (show (4#64) ≠ 6#64 by decide) tag |>.elim
  · exact (show (6#64) ≠ 4#64 by decide) tag |>.elim
  · by_cases six : (family == 6) = true <;> simp [sockaddr, six, Discv5.ShellSockaddr.encoded]

private theorem rejectedNonzero {code : UInt32} (positive : 0 < code.toNat) :
    (Completion.rejected code).error ≠ 0 := by
  intro eq
  have n := congrArg UInt64.toNat eq
  change (BitVec.ofNat 64 code.toNat).toNat = 0 at n
  rw [BitVec.toNat_ofNat] at n
  have cap := code.toBitVec.isLt
  change code.toNat < 2^32 at cap
  rw [Nat.mod_eq_of_lt (by omega : code.toNat < 2^64)] at n
  omega

private theorem childTag {loader table socket dest payload s} (entry : Entry loader table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.tag (atChild s) = endpointTag dest := by
  have enc := childEncoding entry
  cases dest <;> exact enc.2.1

private theorem childFamily {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.family (atChild s) = socket.family.toBitVec :=
  (contextWord entry (childFrame entry) 8 (by decide)).trans entry.socketEncoding.2

theorem expectedPublic {loader peer table peerTable socket other act next s u} {env otherEnv : Environment}
    (left : Entry loader table socket act s) (right : Entry peer peerTable other next u)
    (ready : env.Ready socket act) (peerReady : otherEnv.Ready other next)
    (equal : PublicEq loader peer s u socket other act next env.completion otherEnv.completion) :
    expectedTrace loader s socket act env.completion =
      expectedTrace peer u other next otherEnv.completion := by
  have frameEq : frame s = frame u := by simp [frame, equal.stack]
  have helperEq : helperStack s = helperStack u := by simp [helperStack, equal.stack]
  have setup : setupTrace s = setupTrace u := by
    simp [setupTrace, saveTrace, equal.code, frameEq]
  have pre : preambleTrace s = preambleTrace u := by
    simp [preambleTrace, equal.code, equal.actionPointer, equal.event]
  have callChild : childCallTrace s = childCallTrace u := by
    simp [childCallTrace, equal.code, equal.context]
  have family : familyCheckTrace s = familyCheckTrace u := by simp [familyCheckTrace, equal.code]
  have argTrace : sendSetupTrace s = sendSetupTrace u := by
    simp [sendSetupTrace, equal.code, equal.context, equal.actionPointer]
  have store : eventWriteTrace s = eventWriteTrace u := by simp [eventWriteTrace, equal.code, equal.event]
  have tail : epilogueTrace s = epilogueTrace u := by simp [epilogueTrace, equal.code, frameEq]
  have nativeImport (name : Import) : importTrace loader s name = importTrace peer u name := by
    rw [equal.loader]
    simp [importTrace, equal.code, commonTrace, helperEq]
  cases act with
  | other kind =>
    cases next with
    | other next => simp [expectedTrace, kindRejectedTrace, callerTrace, setup, pre, store, tail]
    | send dest payload => cases congrArg Prod.snd equal.shape
  | send dest payload =>
    cases next with
    | other kind => cases congrArg Prod.snd equal.shape
    | send target bytes =>
      have shape := Option.some.inj (congrArg Prod.snd equal.shape)
      have tagEq := congrArg Prod.fst shape
      have countEq : payload.length = bytes.length := congrArg Prod.snd shape
      have lenEq := layoutLengthPublic equal.family tagEq
      have childPublic : Discv5.ShellSockaddr.ARM64.SamePublic (atChild s) (atChild u) :=
        ⟨congrArg childBase equal.code, congrArg (· + 16#64) equal.actionPointer,
          congrArg (· + 64#64) (congrArg Region.base frameEq),
          (childFamily left).trans ((congrArg UInt64.toBitVec equal.family).trans (childFamily right).symm),
          (childTag left).trans (tagEq.trans (childTag right).symm), congrArg childReturn equal.code⟩
      have canonical : canonicalChild s = canonicalChild u := Discv5.ShellSockaddr.ARM64.MacOS.trace_public childPublic
      by_cases empty : (sockaddr .macos socket.family dest).length = 0
      · have otherEmpty := lenEq.symm.trans empty
        simp [expectedTrace, empty, otherEmpty, familyRejectedTrace, callerTrace, setup, pre,
          callChild, canonical, family, store, tail]
      · have otherNonempty : (sockaddr .macos other.family target).length ≠ 0 := fun p => empty (lenEq.trans p)
        have before : boundaryTrace loader s (canonicalChild s) = boundaryTrace peer u (canonicalChild u) := by
          simp [boundaryTrace, setup, pre, callChild, canonical, family, argTrace, equal.code, nativeImport]
        have call : nativeCall socket s payload.length (sockaddr .macos socket.family dest).length =
            nativeCall other u bytes.length (sockaddr .macos other.family target).length := by
          simp only [nativeCall, sockaddrAddress, frameEq, equal.descriptor, equal.actionPointer, countEq, lenEq]
        have leftRoute : route .macos socket (.send dest payload) = .issue (requestFor socket dest payload) := by
          simp [route, requestFor, empty]
        have rightRoute : route .macos other (.send target bytes) = .issue (requestFor other target bytes) := by
          simp [route, requestFor, otherNonempty]
        have first := ready _ leftRoute
        have second := peerReady _ rightRoute
        have error := equal.error
        have onPeer : boundaryTrace peer s (canonicalChild s) = boundaryTrace peer u (canonicalChild u) := by
          rwa [equal.loader] at before
        have errnoOnPeer : importTrace peer s .errno = importTrace peer u .errno := by
          have h := nativeImport .errno
          rwa [equal.loader] at h
        cases a : env.completion <;> cases b : otherEnv.completion <;>
          rw [a,b] at error <;> rw [a] at first <;> rw [b] at second
        · simp only [expectedTrace, if_neg empty, if_neg otherNonempty, acceptedTrace, call, equal.code, equal.loader, tail]
          rw [onPeer]
        · exact (rejectedNonzero second.1 error.symm).elim
        · exact (rejectedNonzero first.1 error).elim
        · simp only [expectedTrace, if_neg empty, if_neg otherNonempty, failedTrace, call, equal.code,
            equal.loader, store, tail]
          rw [onPeer, errnoOnPeer]

theorem returnedCanonical {loader table socket act s t trace effects phase} {env : Environment}
    (entry : Entry loader table socket act s) (ready : env.Ready socket act)
    (replay : Replay env loader s.pc (continuation s) .idle s trace effects phase t)
    (returned : t.pc = continuation s) :
    ∃ event, Returned env loader s t trace effects event ∧
      Result .macos socket act 0 event (decodedEffects socket effects) ∧
      trace.length ≤ 91 ∧ trace = expectedTrace loader s socket act env.completion := by
  obtain ⟨u, canonical, sent, event, ok, output, length, exactTrace⟩ := returning entry env ready
  obtain ⟨last, ran⟩ := ok.replay
  obtain ⟨rfl, rfl, rfl, _⟩ := Replay.unique (distinctPC entry) replay ran returned ok.pc
  exact ⟨event, ok, output, length, exactTrace⟩

end Discv5.ShellSend.ARM64.MacOS
