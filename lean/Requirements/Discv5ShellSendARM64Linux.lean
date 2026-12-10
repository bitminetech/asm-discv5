import Models.Discv5ShellSendARM64Linux
import Proofs.Discv5ShellSockaddrARM64Fetch

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellSockaddr.ARM64 (Segment)

def MemoryFrame (s t : State) : Prop :=
  (∀ a, ¬writable s a → t.mem.cells a = s.mem.cells a) ∧
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  ∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true

def abiRegisters (s t : State) : Prop :=
  t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
  t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
  t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
  t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
  t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
  t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
  t.readReg64 .lr = s.readReg64 .lr

def ambientState (s : State) : State :=
  {s with pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty, sp := 0}

structure Ambient (s t : State) : Prop where
  state : ambientState t = ambientState s
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

def decodedEffects (socket : Socket) (sent : List SendEffect) : List (Request × Completion) :=
  sent.map fun e => (⟨UInt64.ofNat e.call.descriptor.toNat, socket.identity, e.destination, e.payload⟩, e.completion)

def Span (allowed : Address → Prop) (first : Address) (count : Nat) : Prop :=
  ∀ i < count, allowed (first + BitVec.ofNat 64 i)

def AccessGranted (s : State) (act : Action) (code : Region)
    (a : Discv5.ShellSockaddr.ARM64.Observation) : Prop :=
  Span code.Contains a.pc 4 ∧ s.mem.canExec a.pc 4 = true ∧
  (∀ ptr width, a.read = some (ptr, width) → Span (readable s act) ptr width ∧ s.mem.canRead ptr width = true) ∧
  ∀ ptr width, a.write = some (ptr, width) → Span (writable s) ptr width ∧ s.mem.canWrite ptr width = true

def SendGranted (s : State) (table : DescriptorTable) (socket : Socket)
    (act : Action) (pc : Address) (call : SendCall) : Prop :=
  Span (code s).Contains pc 4 ∧ s.mem.canExec pc 4 = true ∧
  call.number = 206#64 ∧ call.flags = 0#64 ∧ call.descriptor = socket.descriptor.toBitVec ∧
  Owns table socket ∧ call.payloadAddress = s.readReg64 .x1 + 56#64 ∧
  call.destinationAddress = sockaddrAddress s ∧
  (call.destinationLength = 16#64 ∨ call.destinationLength = 28#64) ∧
  Span (actionStorage s act).Contains call.payloadAddress call.payloadLength.toNat ∧
  s.mem.canRead call.payloadAddress call.payloadLength.toNat = true ∧
  Span (frame s).Contains call.destinationAddress call.destinationLength.toNat ∧
  s.mem.canRead call.destinationAddress call.destinationLength.toNat = true

def Granted (s : State) (table : DescriptorTable) (socket : Socket) (act : Action) : Observation → Prop
  | .ordinary a => AccessGranted s act (code s) a
  | .child a => AccessGranted s act (childCode s) a
  | .send pc call => SendGranted s table socket act pc call

def endpointTag : UDPEndpoint → Address
  | .ipv4 .. => 4#64
  | .ipv6 .. => 6#64

def actionShape : Action → UInt64 × Option (Address × Nat)
  | .other kind => (kind, none)
  | .send dest payload => (1, some (endpointTag dest, payload.length))

structure PublicEq (s u : State) (socket other : Socket) (action next : Action) (c d : Completion) : Prop where
  code : s.pc = u.pc
  stack : s.sp = u.sp
  context : (context s).base = (context u).base
  actionPointer : s.readReg64 .x1 = u.readReg64 .x1
  event : (eventStorage s).base = (eventStorage u).base
  caller : continuation s = continuation u
  descriptor : socket.descriptor = other.descriptor
  family : socket.family = other.family
  shape : actionShape action = actionShape next
  error : c.error = d.error

def Peer (s : State) (act : Action) (a : Address) : Prop :=
  ¬ (code s).Contains a ∧ ¬ (childCode s).Contains a ∧
    ¬ readable s act a ∧ ¬ writable s a ∧ s.mem.canWrite a 1 = true

def patch (s : State) (a : Address) (byte : BitVec 8) : State := s.setMem (s.mem.write8 a byte)

abbrev ChildSegment (s : State) := Segment .linux (childBase s.pc) (childReturn s.pc)

inductive Prefix (c : Completion) (s : State) : State → List Observation → List SendEffect → Prop
  | caller {t trace sent} : Replay c s.pc (continuation s) s trace sent t → Prefix c s t trace sent
  | child {start t trace inner sent} :
      Replay c s.pc (continuation s) s trace sent start → start.pc = childBase s.pc →
      ChildSegment s start inner t → Prefix c s t (trace ++ inner.map Observation.child) sent

def sentCalls (trace : List Observation) : List SendCall :=
  trace.filterMap fun
    | .send _ call => some call
    | _ => none

def Delivered (table : DescriptorTable) (socket : Socket) (act : Action)
    (trace : List Observation) (effects : List SendEffect) : Prop :=
  sentCalls trace = effects.map SendEffect.call ∧
    match route .linux socket act with
    | .rejected _ => effects = [] ∧ Owns table socket ∧ pending .idle = none
    | .issue request => ∃ completion,
        decodedEffects socket effects = [(request, completion)] ∧
        NativeSend .linux socket .idle table (.outstanding request) table ∧
        NativeSend .linux socket (.outstanding request) table (.completed request completion) table ∧
        pending (.completed request completion) = none

def CallerConcurrency : Prop :=
  ∀ table socket act c s mid t before after first later,
    Entry table socket act s → EnvironmentReady socket act c →
    Replay c s.pc (continuation s) s before first mid →
    Replay c s.pc (continuation s) mid after later t → t.pc = continuation s →
    (∀ a byte, Peer s act a →
      Replay c s.pc (continuation s) (patch s a byte) before first (patch mid a byte) ∧
      Replay c s.pc (continuation s) (patch mid a byte) after later (patch t a byte)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket act (before ++ after) (first ++ later))

def ChildConcurrency : Prop :=
  ∀ table socket act c s start mid finish t callerBefore callerAfter childBefore childAfter first later,
    Entry table socket act s → EnvironmentReady socket act c →
    Replay c s.pc (continuation s) s callerBefore first start →
    start.pc = childBase s.pc → start.pc ≠ continuation s →
    ChildSegment s start childBefore mid → ChildSegment s mid childAfter finish →
    finish.pc = childReturn s.pc →
    Replay c s.pc (continuation s) finish callerAfter later t → t.pc = continuation s →
    (∀ a byte, Peer s act a →
      Replay c s.pc (continuation s) (patch s a byte) callerBefore first (patch start a byte) ∧
      ChildSegment s (patch start a byte) childBefore (patch mid a byte) ∧
      ChildSegment s (patch mid a byte) childAfter (patch finish a byte) ∧
      Replay c s.pc (continuation s) (patch finish a byte) callerAfter later (patch t a byte)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket act
        (callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter) (first ++ later))

def Preserved (s t : State) : Prop :=
  t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧ abiRegisters s t ∧ Ambient s t

def requirements : Requirements where
  image := linuxImage
  reference := ∀ table socket act c s t trace effects, Entry table socket act s →
    EnvironmentReady socket act c → Finished c s t trace effects →
    ∃ event, encodeEvent s t event ∧
      Result .linux socket act (UInt64.ofBitVec (t.readReg64 .x0)) event (decodedEffects socket effects)
  abi := ∀ table socket act c s t trace effects, Entry table socket act s →
    EnvironmentReady socket act c → Finished c s t trace effects → Preserved s t
  memorySafety := ∀ table socket act c s t trace effects, Entry table socket act s →
    EnvironmentReady socket act c → Finished c s t trace effects →
    (∀ e ∈ trace, Granted s table socket act e) ∧ MemoryFrame s t
  termination := ∀ table socket act c s, Entry table socket act s →
    EnvironmentReady socket act c → ∃ t trace effects, Finished c s t trace effects ∧ trace.length ≤ 65 ∧
      (∀ u other written, Finished c s u other written → u = t ∧ other = trace ∧ written = effects) ∧
      ∀ mid before first, Prefix c s mid before first → before.length ≤ 65
  concurrency := CallerConcurrency ∧ ChildConcurrency
  publicTrace := ∀ table replacement socket other act next c d s u t v trace alternate effects effects',
    Entry table socket act s → Entry replacement other next u →
    EnvironmentReady socket act c → EnvironmentReady other next d →
    PublicEq s u socket other act next c d → Finished c s t trace effects → Finished d u v alternate effects' →
    trace = alternate
  disclosure := ∀ table replacement socket other act next c d s u t v trace alternate effects effects',
    Entry table socket act s → Entry replacement other next u →
    EnvironmentReady socket act c → EnvironmentReady other next d →
    PublicEq s u socket other act next c d → Finished c s t trace effects → Finished d u v alternate effects' →
    t.readReg64 .x0 = v.readReg64 .x0 ∧
      ∃ event, encodeEvent s t event ∧ encodeEvent u v event ∧ MemoryFrame s t ∧ MemoryFrame u v
  timing := ∀ (cost : Observation → Nat) table replacement socket other act next c d s u t v trace alternate effects effects',
    Entry table socket act s → Entry replacement other next u →
    EnvironmentReady socket act c → EnvironmentReady other next d →
    PublicEq s u socket other act next c d → Finished c s t trace effects → Finished d u v alternate effects' →
    (trace.map cost).sum = (alternate.map cost).sum
  effects := ∀ table socket act c s t trace effects, Entry table socket act s →
    EnvironmentReady socket act c → Finished c s t trace effects → Delivered table socket act trace effects

end Discv5.ShellSend.ARM64.Linux
