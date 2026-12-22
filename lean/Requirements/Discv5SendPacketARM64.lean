import Models.Discv5SendPacketARM64
import Requirements.Discv5ActionARM64
import Requirements.Discv5CopyARM64

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

structure Transcript where
  before : List Access
  action : Discv5.Action.ARM64.Transcript
  payload : List Access
  endpointCopy : List Discv5.Copy.ARM64.Observation
  packetSetup : List Access
  copy : List Discv5.Copy.ARM64.Observation
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.payload ++ trace.packetSetup ++ trace.after

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.action.length + trace.endpointCopy.length + trace.copy.length

inductive Completed (initial : State) : State → Transcript → Prop where
  | dropped {a b c t : State} {before branch after : List Access} {action : Discv5.Action.ARM64.Transcript} :
      Replay initial.pc (continuation initial) initial before a →
      a.pc = actionPC initial.pc →
      a.readReg64 .lr = actionResume initial.pc →
      Discv5.Action.ARM64.Completed a b action →
      b.readReg64 .x0 = 0 →
      Replay initial.pc (continuation initial) b branch c →
      branch.length = 1 →
      c.pc = copyResume initial.pc →
      Replay initial.pc (continuation initial) c after t →
      t.pc = continuation initial →
      Completed initial t ⟨before, action, branch, [], [], [], after⟩
  | emitted {a b c d e f t : State} {before payload packetBatch after : List Access}
      {action : Discv5.Action.ARM64.Transcript} {endpointEvents copyEvents : List Discv5.Copy.ARM64.Observation} :
      Replay initial.pc (continuation initial) initial before a →
      a.pc = actionPC initial.pc →
      a.readReg64 .lr = actionResume initial.pc →
      Discv5.Action.ARM64.Completed a b action →
      b.readReg64 .x0 ≠ 0 →
      Replay initial.pc (continuation initial) b payload c →
      c.pc = copyPC initial.pc →
      c.readReg64 .lr = endpointResume initial.pc →
      Discv5.Copy.ARM64.Completed c d endpointEvents →
      Replay initial.pc (continuation initial) d packetBatch e →
      e.pc = copyPC initial.pc →
      e.readReg64 .lr = copyResume initial.pc →
      Discv5.Copy.ARM64.Completed e f copyEvents →
      Replay initial.pc (continuation initial) f after t →
      t.pc = continuation initial →
      Completed initial t ⟨before, action, payload, endpointEvents, packetBatch, copyEvents, after⟩

def actionBytes (s : State) : Region := ⟨Discv5.Action.ARM64.output s, length (packetLength s)⟩
def usedWord (s : State) : Region := ⟨Discv5.Action.ARM64.countField s, 8⟩
def span (r : Region) (a : Address) (width : Nat) : Prop := ∀ i < width, r.Contains (a + BitVec.ofNat 64 i)

def LocalWrite (s : State) (a : Address) : Prop :=
  (stack s).Contains a ∨ (actionStack s).Contains a

def Published (s : State) (r : Send) (t : State) : Prop :=
  t.mem.read64 (usedWord s).base = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ i < endpointOffset, t.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 i) = r.reservation.byte i) ∧
  (∀ i : Fin 32, t.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 (endpointOffset + i.val)) = endpointBytes r.destination r.padding i) ∧
  t.mem.read64 ((actionBytes s).base + BitVec.ofNat 64 lengthOffset) = BitVec.ofNat 64 r.packet.size ∧
  (∀ i < r.packet.size, t.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 (dataOffset + i)) = r.packet[i]!.toBitVec) ∧
  (∀ i, dataOffset + r.packet.size ≤ i → i < length r.packet.size →
    t.mem.read8 ((actionBytes s).base + BitVec.ofNat 64 i) = 0)

def Result (s t : State) (destination : Discv5.SendPacket.Destination) (padding : Fin 32 → UInt8) (packet : ByteArray) : Prop :=
  match reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) destination padding packet with
  | none => ∀ a, ¬ LocalWrite s a → t.mem.cells a = s.mem.cells a
  | some record =>
      Published s record t ∧
      ∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
        t.mem.cells a = s.mem.cells a

def BodyGranted (s : State) (e : Access) : Prop :=
  s.mem.canExec e.pc 4 = true ∧ span (callerCode s) e.pc 4 ∧
  (∀ a w, e.read = some (a,w) → (span (stack s) a w ∨ span (headerLoan s) a w) ∧ s.mem.canRead a w = true) ∧
  (∀ a w, e.write = some (a,w) → (span (stack s) a w ∨ span (actionBytes s) a w) ∧ s.mem.canWrite a w = true)

def CopyGranted (s : State) (source : Region) (e : Discv5.Copy.ARM64.Observation) : Prop :=
  span (copyCode s) e.pc 4 ∧ s.mem.canExec e.pc 4 = true ∧
  (∀ a w, e.read = some (a,w) → span source a w ∧ s.mem.canRead a w = true) ∧
  (∀ a w, e.write = some (a,w) → span (actionBytes s) a w ∧ s.mem.canWrite a w = true)

/-- The wrapper retires at most 34 instructions. The remaining terms bound
the Action reservation, the endpoint Copy, and the prepared-packet Copy. -/
def executionBound (s : State) : Nat :=
  34 + (39 + 4 * length (packetLength s)) + 28 + (5 * packetLength s + 4)

def SamePublic (s u : State) : Prop :=
  s.pc = u.pc ∧ s.sp = u.sp ∧ continuation s = continuation u ∧
    scratch s = scratch u ∧ packetLength s = packetLength u ∧ (endpoint s).base = (endpoint u).base ∧
    Discv5.Action.ARM64.scratchField s = Discv5.Action.ARM64.scratchField u ∧
    Discv5.Action.ARM64.buffer s = Discv5.Action.ARM64.buffer u ∧
    Discv5.Action.ARM64.capacity s = Discv5.Action.ARM64.capacity u ∧
    Discv5.Action.ARM64.used s = Discv5.Action.ARM64.used u

def Protected (s : State) (a : Address) : Prop :=
  (∃ r ∈ readRegions s, r.Contains a) ∨ LocalWrite s a ∨ (Discv5.Action.ARM64.loan s).Contains a

def Reborrowed (s u : State) : Prop := ∀ a, Protected s a → s.mem.cells a = u.mem.cells a

/-- Layout and allocation count determine public timing and access observations.
The endpoint and packet bytes are disclosed through the appended action.
Physical latency is scoped to ordinary RAM with the deployment's fixed public
scheduling and cache context. -/
def publicCost (body : Access → Nat) (action : Discv5.Action.ARM64.Transcript → Nat)
    (copy : Discv5.Copy.ARM64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + action trace.action + (trace.endpointCopy.map copy).sum + (trace.copy.map copy).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image
  reference := ∀ actual s t trace destination padding packet, Entry actual s → Inputs s destination padding packet → Completed s t trace → Result s t destination padding packet
  abi := ∀ actual s t trace, Entry actual s → Completed s t trace →
    t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memorySafety := ∀ actual s t trace, Entry actual s → Completed s t trace →
    (∀ e ∈ trace.body, BodyGranted s e) ∧
    (∀ e ∈ trace.action.body, s.mem.canExec e.pc 4 = true ∧ span (actionCode s) e.pc 4 ∧
      (∀ a w, e.read = some (a,w) → span (actionStack s) a w ∨
        span (Discv5.Action.ARM64.scratchLoan s) a w ∨ span (Discv5.Action.ARM64.loan s) a w) ∧
      (∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧
        (span (actionStack s) a w ∨ span (Discv5.Action.ARM64.loan s) a w))) ∧
    (∀ e ∈ trace.action.child, s.mem.canExec e.pc 4 = true ∧ span (zeroCode s) e.pc 4 ∧
      ∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧ span (Discv5.Action.ARM64.loan s) a w) ∧
    (∀ e ∈ trace.endpointCopy, CopyGranted s (endpoint s) e) ∧
    (∀ e ∈ trace.copy, CopyGranted s (input s) e) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ actual s, Entry actual s → ∃ t trace, Completed s t trace ∧ trace.length ≤ executionBound s ∧
    ∀ u other, Completed s u other → u = t ∧ other = trace
  concurrency := ∀ actual s u t trace destination padding packet, Entry actual s → Entry actual u → SamePublic s u → Reborrowed s u →
    Inputs u destination padding packet → Completed s t trace → ∃ v, Completed u v trace ∧ Result u v destination padding packet
  publicTrace := ∀ actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other ∧
    (∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
      t.mem.cells a = s.mem.cells a ∧ v.mem.cells a = u.mem.cells a)
  timing := ∀ body action copy actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → publicCost body action copy trace = publicCost body action copy other
  effects := ∀ actual s t trace, Entry actual s → Completed s t trace →
    t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab

end Discv5.SendPacket.ARM64
