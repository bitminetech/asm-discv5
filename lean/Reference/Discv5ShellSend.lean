import Reference.Discv5ShellSockaddr

namespace Discv5.ShellSend

open Discv5.ShellSockaddr (UDPEndpoint SockaddrABI Layout sockaddr)

structure Socket where
  descriptor : UInt64
  identity : Nat
  family : UInt64

abbrev DescriptorTable := UInt64 → Option Nat

def Owns (table : DescriptorTable) (socket : Socket) : Prop :=
  table socket.descriptor = some socket.identity

inductive Action where
  | other (kind : UInt64)
  | send (destination : UDPEndpoint) (payload : List UInt8)

def Action.WellFormed : Action → Prop
  | .other kind => kind ≠ 1
  | .send destination payload => destination.wellFormed ∧ payload.length ≤ 1280

def invalidArgument : SockaddrABI → UInt64
  | .windows => 10022
  | .linux | .macos => 22

def unsupportedFamily : SockaddrABI → UInt64
  | .linux => 97
  | .macos => 47
  | .windows => 10047

structure Request where
  descriptor : UInt64
  identity : Nat
  destination : List UInt8
  payload : List UInt8
  deriving DecidableEq

inductive Completion where
  | accepted (count : Nat)
  | rejected (errno : UInt32)
  deriving DecidableEq

def Completion.Valid (abi : SockaddrABI) (request : Request) : Completion → Prop
  | .accepted count => count ≤ request.payload.length
  | .rejected errno =>
    0 < errno.toNat ∧ (match abi with
      | .linux => errno.toNat ≤ 4095
      | .macos | .windows => errno.toNat < 2^31)

def Completion.error : Completion → UInt64
  | .accepted _ => 0
  | .rejected errno => UInt64.ofNat errno.toNat

structure SentEvent where
  size : UInt64 := 24
  kind : UInt64 := 7
  error : UInt64 := 0
  deriving DecidableEq

inductive Decision where
  | rejected (event : SentEvent)
  | issue (request : Request)

def route (abi : SockaddrABI) (socket : Socket) : Action → Decision
  | .other _ => .rejected {error := invalidArgument abi}
  | .send endpoint payload =>
    let destination := sockaddr abi socket.family endpoint
    if destination.length = 0 then .rejected {error := unsupportedFamily abi}
    else .issue ⟨socket.descriptor, socket.identity,
      (List.range destination.length).map destination.byte, payload⟩

inductive Progress where
  | idle
  | outstanding (request : Request)
  | completed (request : Request) (completion : Completion)

def pending : Progress → Option Request
  | .outstanding request => some request
  | .idle | .completed .. => none

/-- Acceptance accounts for the OS operation and its result. Network delivery
is outside the synchronous socket boundary. The descriptor remains owned. -/
inductive NativeSend (abi : SockaddrABI) (socket : Socket) :
    Progress → DescriptorTable → Progress → DescriptorTable → Prop where
  | issue {table request} :
      Owns table socket → request.descriptor = socket.descriptor →
      request.identity = socket.identity →
      NativeSend abi socket .idle table (.outstanding request) table
  | complete {table request completion} :
      Owns table socket → completion.Valid abi request →
      NativeSend abi socket (.outstanding request) table (.completed request completion) table

def PeerMayReplace (socket : Socket) (descriptor : UInt64) : Prop :=
  descriptor ≠ socket.descriptor

def replace (table : DescriptorTable) (descriptor : UInt64) (identity : Option Nat) :
    DescriptorTable :=
  fun current => if current = descriptor then identity else table current

theorem peer_preserves_ownership {table socket descriptor identity}
    (owned : Owns table socket) (other : PeerMayReplace socket descriptor) :
    Owns (replace table descriptor identity) socket := by
  simpa [Owns, replace, Ne.symm other] using owned

inductive Result (abi : SockaddrABI) (socket : Socket) (action : Action) :
    UInt64 → SentEvent → List (Request × Completion) → Prop where
  | rejected {event} :
      route abi socket action = .rejected event →
      Result abi socket action 0 event []
  | os {request completion} :
      route abi socket action = .issue request → completion.Valid abi request →
      Result abi socket action 0 {error := completion.error} [(request, completion)]

theorem rejected_result {abi socket action event status output effects}
    (decision : route abi socket action = .rejected event)
    (result : Result abi socket action status output effects) :
    status = 0 ∧ output = event ∧ effects = [] := by
  cases result with
  | rejected actual => exact ⟨rfl, Decision.rejected.inj (actual.symm.trans decision), rfl⟩
  | os actual _ => cases actual.symm.trans decision

theorem issued_result {abi socket action request status output effects}
    (decision : route abi socket action = .issue request)
    (result : Result abi socket action status output effects) :
    ∃ completion, completion.Valid abi request ∧ status = 0 ∧
      output = {error := completion.error} ∧ effects = [(request, completion)] := by
  cases result with
  | rejected actual => cases actual.symm.trans decision
  | os actual valid =>
    cases Decision.issue.inj (actual.symm.trans decision)
    exact ⟨_, valid, rfl, rfl, rfl⟩

/-- The accepted count records the portion reported as accepted by the OS.
Neither issuance nor completion transfers the socket or caller buffer ownership. -/
def acceptedPayload : Progress → Option (List UInt8)
  | .completed request (.accepted count) => some (request.payload.take count)
  | .idle | .outstanding _ | .completed _ (.rejected _) => none

theorem completion_releases_borrow {abi socket request completion before after}
    (step : NativeSend abi socket (.outstanding request) before (.completed request completion) after) :
    before = after ∧ Owns after socket ∧ pending (.completed request completion) = none := by
  cases step with
  | complete owns _ => exact ⟨rfl, owns, rfl⟩

theorem native_send_peer {abi socket phase table phase' updated descriptor identity}
    (step : NativeSend abi socket phase table phase' updated)
    (peer : PeerMayReplace socket descriptor) :
    NativeSend abi socket phase (replace table descriptor identity) phase'
      (replace updated descriptor identity) := by
  cases step with
  | issue owns descriptor identity =>
    exact .issue (peer_preserves_ownership owns peer) descriptor identity
  | complete owns valid =>
    exact .complete (peer_preserves_ownership owns peer) valid

end Discv5.ShellSend
