import Models.Discv5SendPacketX86_64
import Requirements.Discv5ActionX86_64

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline

structure Transcript where
  before : List Access
  action : Discv5.Action.X86_64.Transcript
  payload : List Access
  endpointCopy : List Discv5.Copy.X86_64.Observation
  packetSetup : List Access
  copy : List Discv5.Copy.X86_64.Observation
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.payload ++ trace.packetSetup ++ trace.after

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.action.length + trace.endpointCopy.length + trace.copy.length

inductive Completed (initial : Cpu) : Cpu → Transcript → Prop where
  | dropped {a b c t : Cpu} {before branch after : List Access} {action : Discv5.Action.X86_64.Transcript} :
      Replay initial.rip (continuation initial) initial before a →
      a.rip = actionPC initial.rip →
      Discv5.Action.X86_64.continuation a = actionResume initial.rip →
      Discv5.Action.X86_64.Completed a b action →
      b.regs.rax = 0 →
      Replay initial.rip (continuation initial) b branch c →
      branch.length = 2 →
      c.rip = sitePC initial.rip 27 →
      Replay initial.rip (continuation initial) c after t →
      t.rip = continuation initial →
      Completed initial t ⟨before, action, branch, [], [], [], after⟩
  | emitted {a b c d e f t : Cpu} {before payload packetSetup after : List Access} {action : Discv5.Action.X86_64.Transcript}
      {endpointCopied copied : List Discv5.Copy.X86_64.Observation} :
      Replay initial.rip (continuation initial) initial before a →
      a.rip = actionPC initial.rip →
      Discv5.Action.X86_64.continuation a = actionResume initial.rip →
      Discv5.Action.X86_64.Completed a b action →
      b.regs.rax ≠ 0 →
      Replay initial.rip (continuation initial) b payload c →
      c.rip = copyPC initial.rip →
      Discv5.Copy.X86_64.continuation c = endpointResume initial.rip →
      Discv5.Copy.X86_64.Completed c d endpointCopied →
      Replay initial.rip (continuation initial) d packetSetup e →
      e.rip = copyPC initial.rip →
      Discv5.Copy.X86_64.continuation e = packetResume initial.rip →
      Discv5.Copy.X86_64.Completed e f copied →
      Replay initial.rip (continuation initial) f after t →
      t.rip = continuation initial →
      Completed initial t ⟨before, action, payload, endpointCopied, packetSetup, copied, after⟩

def actionBytes (s : Cpu) : Region := ⟨Discv5.Action.X86_64.output s, length (packetLength s)⟩
def usedWord (s : Cpu) : Region := ⟨Discv5.Action.X86_64.countField s, 8⟩
def LocalWrite (s : Cpu) (a : Address) : Prop := (stack s).Contains a ∨ (actionStack s).Contains a

def Published (s : Cpu) (r : Send) (t : Cpu) : Prop :=
  t.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ i < endpointOffset, t.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) = r.reservation.byte i) ∧
  (∀ i : Fin 32, t.mem.read ((actionBytes s).base + BitVec.ofNat 64 (endpointOffset + i.val)) =
    endpointBytes r.destination r.padding i) ∧
  t.mem.readSize .q ((actionBytes s).base + BitVec.ofNat 64 lengthOffset) = BitVec.ofNat 64 r.packet.size ∧
  (∀ i < r.packet.size, t.mem.read ((actionBytes s).base + BitVec.ofNat 64 (dataOffset + i)) = r.packet[i]!.toBitVec) ∧
  (∀ i, dataOffset + r.packet.size ≤ i → i < length r.packet.size →
    t.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) = 0)

def Result (s t : Cpu) (destination : Discv5.SendPacket.Destination) (padding : Fin 32 → UInt8) (packet : ByteArray) : Prop :=
  match reference (Discv5.Action.X86_64.capacity s) (Discv5.Action.X86_64.used s) destination padding packet with
  | none => ∀ a, ¬ LocalWrite s a → t.mem.read a = s.mem.read a
  | some record => Published s record t ∧
      ∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
        t.mem.read a = s.mem.read a

def SamePublic (s u : Cpu) : Prop :=
  s.rip = u.rip ∧ s.regs.rsp = u.regs.rsp ∧ continuation s = continuation u ∧
    s.regs.rsi = u.regs.rsi ∧ packetLength s = packetLength u ∧ packetBase s = packetBase u ∧
    Discv5.Action.X86_64.scratchField s = Discv5.Action.X86_64.scratchField u ∧
    Discv5.Action.X86_64.buffer s = Discv5.Action.X86_64.buffer u ∧
    Discv5.Action.X86_64.capacity s = Discv5.Action.X86_64.capacity u ∧
    Discv5.Action.X86_64.used s = Discv5.Action.X86_64.used u

def Protected (s : Cpu) (a : Address) : Prop :=
  (∃ r ∈ readRegions s, r.Contains a) ∨ LocalWrite s a ∨ (Discv5.Action.X86_64.loan s).Contains a

def Reborrowed (s u : Cpu) : Prop := ∀ a, Protected s a → s.mem.read a = u.mem.read a

def BodyGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, let p := e.pc + BitVec.ofNat 64 i
    (callerCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((stack s).Contains p ∨ (returnSlot s).Contains p ∨ (lengthWord s).Contains p) ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a w, e.write = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((stack s).Contains p ∨ (actionBytes s).Contains p) ∧ g.writable p ∧ canonical p = true

def NestedActionGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, let p := e.pc + BitVec.ofNat 64 i
    (actionCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((actionStack s).Contains p ∨ (stack s).Contains p ∨
      (Discv5.Action.X86_64.scratchLoan s).Contains p ∨ (Discv5.Action.X86_64.loan s).Contains p) ∧
    g.readable p ∧ canonical p = true) ∧
  ∀ a w, e.write = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ((actionStack s).Contains p ∨ (Discv5.Action.X86_64.loan s).Contains p) ∧ g.writable p ∧ canonical p = true

def NestedZeroGranted (g : Grants) (s : Cpu) (e : Discv5.Zero.X86_64.Observation) : Prop :=
  (∀ i < e.width, let p := e.fetch + BitVec.ofNat 64 i
    (zeroCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    (actionStack s).Contains p ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a, e.write = some a → (Discv5.Action.X86_64.loan s).Contains a ∧ g.writable a ∧ canonical a = true

def NestedCopyGranted (g : Grants) (s : Cpu) (source : Region) (e : Discv5.Copy.X86_64.Observation) : Prop :=
  (∀ i < e.width, let p := e.fetch + BitVec.ofNat 64 i
    (copyCode s).Contains p ∧ g.executable p) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    (source.Contains p ∨ (stack s).Contains p) ∧ g.readable p) ∧
  ∀ a, e.write = some a → (actionBytes s).Contains a ∧ g.writable a

/-- Layout and allocation count determine the wrapper's public trace. The
endpoint and packet content appears only through the appended action. The timing profile assumes ordinary RAM, a fixed public scheduling
and cache context, and byte-independent REP MOVSB timing for these copies. -/
def publicCost (body : Access → Nat) (action : Discv5.Action.X86_64.Transcript → Nat)
    (copy : Discv5.Copy.X86_64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + action trace.action + (trace.endpointCopy.map copy).sum + (trace.copy.map copy).sum

def requirements : Discv5.Baseline.Requirements where
  image := x86Image
  reference := ∀ g actual s t trace destination padding packet, Entry g actual s → Inputs s destination padding packet → Completed s t trace → Result s t destination padding packet
  abi := ∀ g actual s t trace, Entry g actual s → Completed s t trace →
    t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  memorySafety := ∀ g actual s t trace, Entry g actual s → Completed s t trace →
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.action.body, NestedActionGranted g s e) ∧
    (∀ e ∈ trace.action.child, NestedZeroGranted g s e) ∧
    (∀ e ∈ trace.endpointCopy, NestedCopyGranted g s (endpoint s) e) ∧
    (∀ e ∈ trace.copy, NestedCopyGranted g s (input s) e)
  termination := ∀ g actual s, Entry g actual s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 2740 ∧
    ∀ u other, Completed s u other → u = t ∧ other = trace
  concurrency := ∀ g actual s u t trace destination padding packet, Entry g actual s → Entry g actual u → SamePublic s u → Reborrowed s u →
    Inputs u destination padding packet → Completed s t trace → ∃ v, Completed u v trace ∧ Result u v destination padding packet
  publicTrace := ∀ g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other ∧
    (∀ a, ¬ LocalWrite s a → ¬ (actionBytes s).Contains a → ¬ (usedWord s).Contains a →
      t.mem.read a = s.mem.read a ∧ v.mem.read a = u.mem.read a)
  timing := ∀ body action copy g actual s u t v trace other, Entry g actual s → Entry g actual u → SamePublic s u →
    Completed s t trace → Completed u v other → publicCost body action copy trace = publicCost body action copy other
  effects := ∀ g actual s t trace, Entry g actual s → Completed s t trace →
    t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits

end Discv5.SendPacket.X86_64
