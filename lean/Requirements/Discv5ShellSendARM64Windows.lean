import Proofs.Discv5ShellSendARM64WindowsABI
import Proofs.Discv5ShellSockaddrARM64Fetch

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellSockaddr.ARM64 (Segment)

def Finished (env : Environment) (sendAPI errorAPI : Address) (s t : State)
    (trace : List Observation) (effects : List SendEffect) : Prop :=
  ∃ phase, Replay env s.pc (continuation s) sendAPI errorAPI .idle s trace effects phase t ∧
    t.pc = continuation s

def decodedEffects (socket : Socket) (sent : List SendEffect) : List (Request × Completion) :=
  sent.map fun e => (⟨UInt64.ofNat e.call.descriptor.toNat, socket.identity, e.destination, e.payload⟩, e.completion)

def Span (allowed : Address → Prop) (first : Address) (count : Nat) : Prop :=
  ∀ i < count, allowed (first + BitVec.ofNat 64 i)

def AccessGranted (s : State) (code : Address → Prop) (reader : Address → Prop)
    (a : Discv5.ShellSockaddr.ARM64.Observation) : Prop :=
  Span code a.pc 4 ∧ s.mem.canExec a.pc 4 = true ∧
  (∀ ptr width, a.read = some (ptr, width) → Span reader ptr width ∧ s.mem.canRead ptr width = true) ∧
  ∀ ptr width, a.write = some (ptr, width) → Span (writable s) ptr width ∧ s.mem.canWrite ptr width = true

def SendGranted (s : State) (table : DescriptorTable) (socket : Socket)
    (act : Action) (call : SendCall) : Prop :=
  call.flags = 0#32 ∧ call.descriptor = socket.descriptor.toBitVec ∧
  Owns table socket ∧ call.payloadAddress = s.readReg64 .x1 + 56#64 ∧
  call.destinationAddress = sockaddrAddress s ∧
  (call.destinationLength = 16#32 ∨ call.destinationLength = 28#32) ∧
  Span (actionStorage s act).Contains call.payloadAddress call.payloadLength.toNat ∧
  s.mem.canRead call.payloadAddress call.payloadLength.toNat = true ∧
  Span (frame s).Contains call.destinationAddress call.destinationLength.toNat ∧
  s.mem.canRead call.destinationAddress call.destinationLength.toNat = true

def Granted (sendAPI errorAPI : Address) (s : State) (table : DescriptorTable) (socket : Socket)
    (act : Action) : Observation → Prop
  | .ordinary a => AccessGranted s
      (fun p => (code s).Contains p ∨ (Region.mk (sendThunk s.pc) 12).Contains p ∨
        (Region.mk (errorThunk s.pc) 12).Contains p)
      (fun p => readable s act p ∨ (Region.mk (sendSlot s.pc) 8).Contains p ∨
        (Region.mk (errorSlot s.pc) 8).Contains p) a
  | .child a => AccessGranted s (childCode s).Contains (readable s act) a
  | .send pc call => pc = sendAPI ∧ s.mem.canExec pc 4 = true ∧ SendGranted s table socket act call
  | .getError pc => pc = errorAPI ∧ s.mem.canExec pc 4 = true

def endpointTag : UDPEndpoint → Address
  | .ipv4 .. => 4#64
  | .ipv6 .. => 6#64

def actionShape : Action → UInt64 × Option (Address × Nat)
  | .other kind => (kind, none)
  | .send dest payload => (1, some (endpointTag dest, payload.length))

structure PublicEq (s u : State) (socket other : Socket) (action next : Action)
    (env otherEnv : Environment) : Prop where
  code : s.pc = u.pc
  stack : s.sp = u.sp
  context : (context s).base = (context u).base
  actionPointer : s.readReg64 .x1 = u.readReg64 .x1
  event : (eventStorage s).base = (eventStorage u).base
  caller : continuation s = continuation u
  descriptor : socket.descriptor = other.descriptor
  family : socket.family = other.family
  shape : actionShape action = actionShape next
  error : env.completion.error = otherEnv.completion.error

def Peer (sendAPI errorAPI : Address) (s : State) (act : Action) (a : Address) : Prop :=
  ¬ (code s).Contains a ∧ ¬ (childCode s).Contains a ∧
    (∀ r ∈ imports s.pc, ¬r.Contains a) ∧
    (∀ i < 4, a ≠ sendAPI + BitVec.ofNat 64 i ∧ a ≠ errorAPI + BitVec.ofNat 64 i) ∧
    ¬ readable s act a ∧ ¬ writable s a ∧ s.mem.canWrite a 1 = true

def patch (s : State) (a : Address) (byte : BitVec 8) : State := s.setMem (s.mem.write8 a byte)

abbrev ChildSegment (s : State) := Segment .windows (childBase s.pc) (childReturn s.pc)

inductive Prefix (env : Environment) (sendAPI errorAPI : Address) (s : State) :
    ErrorState → State → List Observation → List SendEffect → Prop
  | caller {phase t trace sent} :
      Replay env s.pc (continuation s) sendAPI errorAPI .idle s trace sent phase t →
      Prefix env sendAPI errorAPI s phase t trace sent
  | child {phase start t trace inner sent} :
      Replay env s.pc (continuation s) sendAPI errorAPI .idle s trace sent phase start →
      start.pc = childBase s.pc → ChildSegment s start inner t →
      Prefix env sendAPI errorAPI s phase t (trace ++ inner.map Observation.child) sent

def sentCalls (trace : List Observation) : List SendCall :=
  trace.filterMap fun
    | .send _ call => some call
    | _ => none

def errorCalls (trace : List Observation) : Nat :=
  (trace.filter fun event => match event with | .getError _ => true | _ => false).length

def Delivered (table : DescriptorTable) (socket : Socket) (act : Action)
    (trace : List Observation) (effects : List SendEffect) : Prop :=
  sentCalls trace = effects.map SendEffect.call ∧
    match route .windows socket act with
    | .rejected _ => effects = [] ∧ errorCalls trace = 0 ∧ Owns table socket ∧ pending .idle = none
    | .issue request => ∃ completion,
        decodedEffects socket effects = [(request, completion)] ∧
        errorCalls trace = (match completion with | .rejected _ => 1 | .accepted _ => 0) ∧
        NativeSend .windows socket .idle table (.outstanding request) table ∧
        NativeSend .windows socket (.outstanding request) table (.completed request completion) table ∧
        pending (.completed request completion) = none

def CallerConcurrency : Prop :=
  ∀ sendAPI errorAPI table socket act env s mid t phase final before after first later,
    Entry sendAPI errorAPI table socket act s → env.Ready socket act →
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s before first phase mid →
    Replay env s.pc (continuation s) sendAPI errorAPI phase mid after later final t →
    t.pc = continuation s →
    (∀ a byte, Peer sendAPI errorAPI s act a →
      Replay env s.pc (continuation s) sendAPI errorAPI .idle (patch s a byte) before first phase (patch mid a byte) ∧
      Replay env s.pc (continuation s) sendAPI errorAPI phase (patch mid a byte) after later final (patch t a byte)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket act (before ++ after) (first ++ later))

def ChildConcurrency : Prop :=
  ∀ sendAPI errorAPI table socket act env s start mid finish t phase final
      callerBefore callerAfter childBefore childAfter first later,
    Entry sendAPI errorAPI table socket act s → env.Ready socket act →
    Replay env s.pc (continuation s) sendAPI errorAPI .idle s callerBefore first phase start →
    start.pc = childBase s.pc → start.pc ≠ continuation s →
    ChildSegment s start childBefore mid → ChildSegment s mid childAfter finish →
    finish.pc = childReturn s.pc →
    Replay env s.pc (continuation s) sendAPI errorAPI phase finish callerAfter later final t →
    t.pc = continuation s →
    (∀ a byte, Peer sendAPI errorAPI s act a →
      Replay env s.pc (continuation s) sendAPI errorAPI .idle (patch s a byte) callerBefore first phase (patch start a byte) ∧
      ChildSegment s (patch start a byte) childBefore (patch mid a byte) ∧
      ChildSegment s (patch mid a byte) childAfter (patch finish a byte) ∧
      Replay env s.pc (continuation s) sendAPI errorAPI phase (patch finish a byte) callerAfter later final (patch t a byte)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket act
        (callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter) (first ++ later))

def Preserved (s t : State) : Prop :=
  t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧ abiRegisters s t ∧ Ambient s t

def requirements : Requirements where
  image := image
  reference := ∀ sendAPI errorAPI table socket act env s t trace effects, Entry sendAPI errorAPI table socket act s →
    env.Ready socket act → Finished env sendAPI errorAPI s t trace effects →
    ∃ event, encodeEvent s t event ∧
      Result .windows socket act (UInt64.ofBitVec (t.readReg64 .x0)) event (decodedEffects socket effects)
  abi := ∀ sendAPI errorAPI table socket act env s t trace effects, Entry sendAPI errorAPI table socket act s →
    env.Ready socket act → Finished env sendAPI errorAPI s t trace effects → Preserved s t
  memorySafety := ∀ sendAPI errorAPI table socket act env s t trace effects,
    Entry sendAPI errorAPI table socket act s → env.Ready socket act → Finished env sendAPI errorAPI s t trace effects →
    (∀ e ∈ trace, Granted sendAPI errorAPI s table socket act e) ∧ MemoryFrame s t
  termination := ∀ sendAPI errorAPI table socket act env s, Entry sendAPI errorAPI table socket act s →
    env.Ready socket act → ∃ t trace effects, Finished env sendAPI errorAPI s t trace effects ∧ trace.length ≤ 75 ∧
      (∀ u other written, Finished env sendAPI errorAPI s u other written →
        u = t ∧ other = trace ∧ written = effects) ∧
      ∀ phase mid before first, Prefix env sendAPI errorAPI s phase mid before first → before.length ≤ 75
  concurrency := CallerConcurrency ∧ ChildConcurrency
  publicTrace := ∀ sendAPI errorAPI table replacement socket other act next env otherEnv s u t v
      trace alternate effects effects',
    Entry sendAPI errorAPI table socket act s → Entry sendAPI errorAPI replacement other next u →
    env.Ready socket act → otherEnv.Ready other next → PublicEq s u socket other act next env otherEnv →
    Finished env sendAPI errorAPI s t trace effects → Finished otherEnv sendAPI errorAPI u v alternate effects' →
    trace = alternate
  disclosure := ∀ sendAPI errorAPI table replacement socket other act next env otherEnv s u t v
      trace alternate effects effects',
    Entry sendAPI errorAPI table socket act s → Entry sendAPI errorAPI replacement other next u →
    env.Ready socket act → otherEnv.Ready other next → PublicEq s u socket other act next env otherEnv →
    Finished env sendAPI errorAPI s t trace effects → Finished otherEnv sendAPI errorAPI u v alternate effects' →
    t.readReg64 .x0 = v.readReg64 .x0 ∧
      ∃ event, encodeEvent s t event ∧ encodeEvent u v event ∧ MemoryFrame s t ∧ MemoryFrame u v
  timing := ∀ (cost : Observation → Nat) sendAPI errorAPI table replacement socket other act next env otherEnv
      s u t v trace alternate effects effects',
    Entry sendAPI errorAPI table socket act s → Entry sendAPI errorAPI replacement other next u →
    env.Ready socket act → otherEnv.Ready other next → PublicEq s u socket other act next env otherEnv →
    Finished env sendAPI errorAPI s t trace effects → Finished otherEnv sendAPI errorAPI u v alternate effects' →
    (trace.map cost).sum = (alternate.map cost).sum
  effects := ∀ sendAPI errorAPI table socket act env s t trace effects, Entry sendAPI errorAPI table socket act s →
    env.Ready socket act → Finished env sendAPI errorAPI s t trace effects → Delivered table socket act trace effects

end Discv5.ShellSend.ARM64.Windows
