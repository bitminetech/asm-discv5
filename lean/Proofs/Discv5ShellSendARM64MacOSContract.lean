import Proofs.Discv5ShellSendARM64MacOSError

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)

set_option maxRecDepth 6500

def decodedEffects (socket : Socket) (sent : List SendEffect) : List (Request × Completion) :=
  sent.map fun e => (⟨UInt64.ofNat e.call.descriptor.toNat, socket.identity, e.destination, e.payload⟩, e.completion)

def requestFor (socket : Socket) (dest : Discv5.ShellSockaddr.UDPEndpoint) (payload : List UInt8) : Request :=
  let layout := sockaddr .macos socket.family dest
  ⟨socket.descriptor, socket.identity, (List.range layout.length).map layout.byte, payload⟩

theorem requestMatches {loader env socket dest payload s t trace}
    (issued : SendBoundary loader env socket dest payload s t trace)
    (descriptorFits : socket.descriptor.toNat < 2^31) :
    decodedEffects socket [transferred env.completion t] =
      [(requestFor socket dest payload, env.completion)] := by
  have descriptor : UInt64.ofNat (arguments t).descriptor.toNat = socket.descriptor := by
    rw [issued.args]
    change UInt64.ofNat (socket.descriptor.toBitVec.truncate 32).toNat = _
    simp only [BitVec.truncate, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
    rw [Nat.mod_eq_of_lt (by omega : socket.descriptor.toNat < 2^32), UInt64.ofNat_toNat]
  simp [decodedEffects, transferred, requestFor, descriptor, issued.destinationBytes, issued.payloadBytes]

def expectedTrace (loader : Loader) (s : State) (socket : Socket) (action : Action) (completion : Completion) :
    List Observation :=
  match action with
  | .other _ => kindRejectedTrace s
  | .send dest payload =>
    let size := (sockaddr .macos socket.family dest).length
    if size = 0 then familyRejectedTrace s
    else
      let before := boundaryTrace loader s (canonicalChild s)
      let call := nativeCall socket s payload.length size
      match completion with
      | .accepted _ => acceptedTrace loader s before call
      | .rejected _ => failedTrace loader s before call

theorem returning {loader table socket action s}
    (entry : Entry loader table socket action s)
    (env : Environment) (environment : env.Ready socket action) :
    ∃ t trace sent event, Returned env loader s t trace sent event ∧
      Result .macos socket action 0 event (decodedEffects socket sent) ∧ trace.length ≤ 91 ∧ trace = expectedTrace loader s socket action env.completion := by
  cases action with
  | other kind =>
    obtain ⟨t, trace, returned, bound, traceEq⟩ := rejectsKind entry env
    exact ⟨t, trace, [], _, returned, .rejected rfl, by omega, traceEq⟩
  | send dest payload =>
    by_cases empty : (sockaddr .macos socket.family dest).length = 0
    · obtain ⟨t, trace, returned, bound, traceEq⟩ := rejectsFamily entry env empty
      have route : route .macos socket (.send dest payload) = .rejected {error := 47} := by
        simp [Discv5.ShellSend.route, empty, unsupportedFamily]
      exact ⟨t, trace, [], _, returned, .rejected route, by omega, by simpa [expectedTrace, empty] using traceEq⟩
    · obtain ⟨t, before, issued⟩ := boundary entry env empty
      have route : route .macos socket (.send dest payload) = .issue (requestFor socket dest payload) := by
        simp [Discv5.ShellSend.route, empty, requestFor]
      have permitted := environment _ route
      have exactRequest := requestMatches issued entry.descriptorFits
      cases complete : env.completion with
      | accepted count =>
        have countBound : count ≤ payload.length := by
          simpa [complete, Completion.Valid, requestFor] using permitted
        obtain ⟨u, trace, returned, bound, traceEq⟩ := acceptance entry issued complete countBound
        refine ⟨u, trace, _, _, returned, ?_, by omega, ?_⟩
        · rw [exactRequest, complete]
          exact .os (completion := .accepted count) route (by simpa [Completion.Valid, requestFor] using countBound)
        · simp [traceEq, issued.canonical, issued.args, expectedTrace, empty]
      | rejected code =>
        obtain ⟨u, trace, returned, bound, traceEq⟩ := failure entry issued complete
        refine ⟨u, trace, _, _, returned, ?_, bound, ?_⟩
        · rw [exactRequest, complete]
          exact .os route (by simpa [complete] using permitted)
        · simp [traceEq, issued.canonical, issued.args, expectedTrace, empty]

/-- The named Darwin import can deliver enabled pthread cancellation
after the EINTR error path has released its user-memory accesses. A
pre-syscall cancellation issues no socket operation. An interrupted syscall
has no successful acceptance receipt. Any OS-internal activity before
that interruption is external. -/
inductive DarwinCancellation where
  | pendingAtEntry
  | interruptedAfterEntry
  deriving DecidableEq

/-- Shell-owned observations stop at handoff, after Darwin has relinquished
the borrowed native input ranges. The phase records whether a network
operation was entered, with its internal activity left to the OS contract. -/
structure CancellationEffects where
  enteredSocketOperation : Bool
  retainsInputLoan : Bool
  pendingCompletion : Bool
  eventPublished : Bool
  shellResumes : Bool
  deriving DecidableEq

def DarwinCancellation.effects (timing : DarwinCancellation) : CancellationEffects :=
  ⟨timing == .interruptedAfterEntry, false, false, false, false⟩

/-- There is no shell result after this terminal transfer to libpthread.
The numerical event bytes describe the last private shell write and are
not a published event. The runtime and caller own subsequent activity. -/
inductive Terminal (loader : Loader) (env : Environment) (socket : Socket)
    (dest : Discv5.ShellSockaddr.UDPEndpoint) (payload : List UInt8) (s : State)
    (timing : DarwinCancellation) : List Observation → CancellationEffects → Prop where
  | transfer {atSend before} (issued : SendBoundary loader env socket dest payload s atSend before)
      (bound : (before ++ [Observation.send atSend.pc (arguments atSend)]).length ≤ 67) :
      Terminal loader env socket dest payload s timing
        (before ++ [Observation.send atSend.pc (arguments atSend)]) timing.effects

theorem cancellation {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment)
    (nonempty : (sockaddr .macos socket.family dest).length ≠ 0) (timing : DarwinCancellation) :
    ∃ trace, Terminal loader env socket dest payload s timing trace timing.effects ∧ Owns table socket := by
  obtain ⟨t, before, issued⟩ := boundary entry env nonempty
  exact ⟨_, .transfer issued (by simp; have h := issued.bound; omega), entry.owns⟩

end Discv5.ShellSend.ARM64.MacOS
