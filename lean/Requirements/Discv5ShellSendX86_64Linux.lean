import Models.Discv5ShellSendX86_64Linux
import Proofs.Discv5ShellSockaddrX86_64Fetch

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  (∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬ writes s a → t.mem.read a = s.mem.read a

def Executable (g : Grants) (r : Region) (pc : Val) (width : Nat) : Prop :=
  ∀ i < width, let a := pc + BitVec.ofNat 64 i
    r.Contains a ∧ g.executable a ∧ canonical a = true

def Readable (g : Grants) (allowed : Val → Prop) (loc : Val) (width : Nat) : Prop :=
  ∀ i < width, let a := loc + BitVec.ofNat 64 i
    allowed a ∧ g.readable a ∧ canonical a = true

def Writable (g : Grants) (allowed : Val → Prop) (loc : Val) (width : Nat) : Prop :=
  ∀ i < width, let a := loc + BitVec.ofNat 64 i
    allowed a ∧ g.writable a ∧ canonical a = true

def AccessGranted (g : Grants) (s : Cpu) (action : Action) (code : Region) (a : Access) : Prop :=
  Executable g code a.pc a.width ∧
  (∀ ptr n, a.read = some (ptr, n) → Readable g (reads s action) ptr n) ∧
  ∀ ptr n, a.write = some (ptr, n) → Writable g (writes s) ptr n

def SendGranted (g : Grants) (s : Cpu) (table : DescriptorTable) (socket : Socket)
    (action : Action) (pc : Val) (call : SendCall) : Prop :=
  Executable g (text s.rip) pc 2 ∧
  call.number = 44 ∧ call.flags = 0 ∧ call.descriptor = socket.descriptor.toBitVec ∧
  Owns table socket ∧ call.payloadAddress = s.regs.rsi + 56 ∧
  call.destinationAddress = sockaddrAddress s ∧
  (call.destinationLength = 16 ∨ call.destinationLength = 28) ∧
  Readable g (actionRegion s action).Contains call.payloadAddress call.payloadLength.toNat ∧
  Readable g (frame s.regs.rsp).Contains call.destinationAddress call.destinationLength.toNat

def Granted (g : Grants) (s : Cpu) (table : DescriptorTable) (socket : Socket)
    (action : Action) : Observation → Prop
  | .ordinary a => AccessGranted g s action (text s.rip) a
  | .child a => AccessGranted g s action (childText s.rip) a
  | .send pc call => SendGranted g s table socket action pc call

def accounted (socket : Socket) (effects : List SendEffect) : List (Request × Completion) :=
  effects.map fun e =>
    (⟨UInt64.ofBitVec e.call.descriptor, socket.identity, e.destination, e.payload⟩, e.completion)

def sentCalls (trace : List Observation) : List SendCall :=
  trace.filterMap fun
    | .send _ call => some call
    | _ => none

def Delivered (table : DescriptorTable) (socket : Socket) (action : Action)
    (trace : List Observation) (effects : List SendEffect) : Prop :=
  sentCalls trace = effects.map SendEffect.call ∧
    match route .linux socket action with
    | .rejected _ => effects = [] ∧ Owns table socket ∧ pending .idle = none
    | .issue request => ∃ completion,
        accounted socket effects = [(request, completion)] ∧
        NativeSend .linux socket .idle table (.outstanding request) table ∧
        NativeSend .linux socket (.outstanding request) table (.completed request completion) table ∧
        pending (.completed request completion) = none

def Peer (g : Grants) (s : Cpu) (action : Action) (a : Val) : Prop :=
  ¬ (text s.rip).Contains a ∧ ¬ (childText s.rip).Contains a ∧
  ¬ reads s action a ∧ ¬ writes s a ∧ g.writable a ∧ canonical a = true

def patchMemory (m : Mem) (a : Val) (byte : BitVec 8) : Mem :=
  ⟨(m.bytes.map fun (p, v) => (p, if p = a then byte else v)) ++ [(a, byte)]⟩

def patch (s : Cpu) (a : Val) (byte : BitVec 8) : Cpu :=
  {s with mem := patchMemory s.mem a byte}

def endpointTag : Discv5.ShellSockaddr.UDPEndpoint → UInt64
  | .ipv4 .. => 4
  | .ipv6 .. => 6

def actionShape : Action → UInt64 × Option (UInt64 × Nat)
  | .other kind => (kind, none)
  | .send endpoint bytes => (1, some (endpointTag endpoint, bytes.length))

/-- Branches can reveal the action kind, socket family, endpoint family,
boundary success and the public length. The payload and network address are
released at the authorized socket boundary. The caller controls the invocation
timing and publication of the resulting SentEvent. -/
def PublicEq (s u : Cpu) (socket other : Socket) (action next : Action)
    (c d : SendCompletion) : Prop :=
  s.rip = u.rip ∧ s.regs.rsp = u.regs.rsp ∧ s.regs.rdi = u.regs.rdi ∧
  s.regs.rsi = u.regs.rsi ∧ s.regs.rdx = u.regs.rdx ∧ continuation s = continuation u ∧
  socket.descriptor = other.descriptor ∧ socket.family = other.family ∧
  actionShape action = actionShape next ∧ c.reply.error = d.reply.error

def ChildSegment (s : Cpu) :=
  Discv5.ShellSockaddr.X86_64.Segment .linux (childBase s.rip) (s.rip + 81)

/-- Prefixes include scheduler boundaries between individual child instructions. -/
inductive Prefix (c : SendCompletion) (s : Cpu) :
    Cpu → List Observation → List SendEffect → Prop where
  | caller {t trace effects} : Replay c s.rip (continuation s) s trace effects t →
    Prefix c s t trace effects
  | child {start t trace events effects} :
    Replay c s.rip (continuation s) s trace effects start →
    start.rip = childBase s.rip →
    ChildSegment s start events t →
    Prefix c s t (trace ++ events.map Observation.child) effects

def CallerConcurrency : Prop :=
  ∀ g table socket action c s mid t before after first later,
    Entry g table socket action s → EnvironmentReady socket action c →
    Replay c s.rip (continuation s) s before first mid →
    Replay c s.rip (continuation s) mid after later t → t.rip = continuation s →
    (∀ a byte, Peer g s action a →
      Replay c s.rip (continuation s) (patch s a byte) before first (patch mid a byte) ∧
      Replay c s.rip (continuation s) (patch mid a byte) after later (patch t a byte)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket action (before ++ after) (first ++ later))

def ChildConcurrency : Prop :=
  ∀ g table socket action c s start mid finish t callerBefore callerAfter childBefore childAfter first later,
    Entry g table socket action s → EnvironmentReady socket action c →
    Replay c s.rip (continuation s) s callerBefore first start →
    start.rip = childBase s.rip → start.rip ≠ continuation s →
    ChildSegment s start childBefore mid → ChildSegment s mid childAfter finish →
    finish.rip = s.rip + 81 →
    Replay c s.rip (continuation s) finish callerAfter later t → t.rip = continuation s →
    (∀ a byte, Peer g s action a →
      Replay c s.rip (continuation s) (patch s a byte) callerBefore first (patch start a byte) ∧
      ChildSegment s (patch start a byte) childBefore (patch mid a byte) ∧
      ChildSegment s (patch mid a byte) childAfter (patch finish a byte) ∧
      Replay c s.rip (continuation s) (patch finish a byte) callerAfter later (patch t a byte)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket action
        (callerBefore ++ (childBefore ++ childAfter).map Observation.child ++ callerAfter) (first ++ later))

def requirements : Requirements where
  image := linuxImage
  reference := ∀ g table socket action c s t trace effects, Entry g table socket action s →
    EnvironmentReady socket action c → Finished c s t trace effects →
    ∃ event, encodeEvent s t event ∧
      Result .linux socket action (UInt64.ofBitVec t.regs.rax) event (accounted socket effects)
  abi := ∀ g table socket action c s t trace effects, Entry g table socket action s →
    EnvironmentReady socket action c → Finished c s t trace effects → Preserved s t
  memorySafety := ∀ g table socket action c s t trace effects, Entry g table socket action s →
    EnvironmentReady socket action c → Finished c s t trace effects →
    (∀ e ∈ trace, Granted g s table socket action e) ∧ Frame s t
  termination := ∀ g table socket action c s, Entry g table socket action s →
    EnvironmentReady socket action c → ∃ t trace effects,
      Finished c s t trace effects ∧ trace.length ≤ 72 ∧
      (∀ u other observed, Finished c s u other observed → u = t ∧ other = trace ∧ observed = effects) ∧
      ∀ mid before observed, Prefix c s mid before observed → before.length ≤ 72
  concurrency := CallerConcurrency ∧ ChildConcurrency
  publicTrace := ∀ g h table replacement socket other action next c d s u t v trace readsTrace writes otherWrites,
    Entry g table socket action s → Entry h replacement other next u →
    EnvironmentReady socket action c → EnvironmentReady other next d →
    PublicEq s u socket other action next c d →
    Finished c s t trace writes → Finished d u v readsTrace otherWrites → trace = readsTrace
  disclosure := ∀ g h table replacement socket other action next c d s u t v trace readsTrace writes otherWrites,
    Entry g table socket action s → Entry h replacement other next u →
    EnvironmentReady socket action c → EnvironmentReady other next d →
    PublicEq s u socket other action next c d →
    Finished c s t trace writes → Finished d u v readsTrace otherWrites →
    t.regs.rax = v.regs.rax ∧ ∃ event, encodeEvent s t event ∧ encodeEvent u v event ∧ Frame s t ∧ Frame u v
  timing := ∀ (cost : Observation → Nat) g h table replacement socket other action next c d s u t v trace readsTrace writes otherWrites,
    Entry g table socket action s → Entry h replacement other next u →
    EnvironmentReady socket action c → EnvironmentReady other next d →
    PublicEq s u socket other action next c d →
    Finished c s t trace writes → Finished d u v readsTrace otherWrites →
    (trace.map cost).sum = (readsTrace.map cost).sum
  effects := ∀ g table socket action c s t trace effects, Entry g table socket action s →
    EnvironmentReady socket action c → Finished c s t trace effects →
    Delivered table socket action trace effects

end Discv5.ShellSend.X86_64.Linux
