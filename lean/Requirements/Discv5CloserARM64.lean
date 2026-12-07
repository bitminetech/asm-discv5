import Models.Discv5CloserARM64

namespace Discv5.Requirements.Closer.ARM64

open Arm64 Discv5.Baseline Discv5.Model.Closer.ARM64

def left (s : State) : Address := s.readReg64 (.gpr 0)
def right (s : State) : Address := s.readReg64 (.gpr 1)
def target (s : State) : Address := s.readReg64 (.gpr 2)
def continuation (s : State) : Address := s.readReg64 (.gpr 30)

def leftExtent (s : State) : Region := ⟨left s, 32⟩
def rightExtent (s : State) : Region := ⟨right s, 32⟩
def targetExtent (s : State) : Region := ⟨target s, 32⟩
def codeExtent (s : State) : Region := ⟨s.pc, 68⟩

/-- The caller supplies three stable 32-byte readable ranges. They contain
network-order node IDs and may alias. The platform must implement ordinary
little-endian RAM loads for these ranges and preserve permissions and executable
code through the call. The continuation is outside the leaf and executable. -/
structure Entry (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  codeValid : (codeExtent s).Valid
  live : s.status = .Running
  leftValid : (leftExtent s).Valid
  rightValid : (rightExtent s).Valid
  targetValid : (targetExtent s).Valid
  leftRead : readable s (left s)
  rightRead : readable s (right s)
  targetRead : readable s (target s)
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ site : Fin 17, continuation s ≠ sitePC s.pc site

def referenceResult (s : State) : Address :=
  Reference.Closer.compare (Reference.Closer.pack (word s.mem (left s)) 0 4)
    (Reference.Closer.pack (word s.mem (right s)) 0 4)
    (Reference.Closer.pack (word s.mem (target s)) 0 4)

def Completed (s final : State) (trace : List Observation) : Prop :=
  Replay s.pc s trace final ∧ final.pc = continuation s

inductive NativePrefix (initial : State) : Nat → State → State → Prop
  | done (s : State) : NativePrefix initial 0 s s
  | step {n : Nat} {s next final : State}
      (inside : s.pc ≠ continuation initial)
      (retired : Step (program initial.pc) s next)
      (tail : NativePrefix initial n next final) :
      NativePrefix initial (n + 1) s final

/-- The node IDs of the two candidates are derived from public keys and are
public operands of candidate ordering. The lookup target value may be private
even when it is a public node's ID. Only its base address is public. -/
def PublicEq (a b : State) : Prop :=
  a.pc = b.pc ∧ left a = left b ∧ right a = right b ∧ target a = target b ∧
    continuation a = continuation b ∧
    ∀ i < 4, word a.mem (left a) i = word b.mem (left b) i ∧
      word a.mem (right a) i = word b.mem (right b) i

def LeaseAgreement (a b : State) : Prop :=
  PublicEq a b ∧ ∀ i < 4, word a.mem (target a) i = word b.mem (target b) i

/-- The ABI emits only the ordering bit. The caller keeps volatile registers
and flags containing masked words or input-derived values private and is
responsible for invocation timing, preparation and use of the result. -/
def DisclosedEq (a b : State) : Prop :=
  PublicEq a b ∧ referenceResult a = referenceResult b

def ReadAllowed (s : State) (read : Address × Nat) : Prop :=
  read.2 = 8 ∧ s.mem.canRead read.1 8 = true ∧
    ((∀ i < 8, (leftExtent s).Contains (read.1 + BitVec.ofNat 64 i)) ∨
     (∀ i < 8, (rightExtent s).Contains (read.1 + BitVec.ofNat 64 i)) ∨
     (∀ i < 8, (targetExtent s).Contains (read.1 + BitVec.ofNat 64 i)))

/-- Architectural timing is charged by instruction site and memory address.
Only fixed-form scalar operations, including byte reversal and comparison,
are present. Branch outcomes depend on the public IDs and index. A physical
timing claim additionally depends on platform conformance for the admitted
operations. This model has no speculative, interrupt or hardware-sampling
observations. -/
structure PublicTiming where
  retire : Address → Nat
  read : Address → Nat → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map (fun (address, width) => model.read address width)).getD 0).sum

def admitted : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.RegOffset (.gpr _) (.gpr _) .UXTX 0) |
    .moveWide .W64 .MOVZ (.gpr _) _ 0 |
    .logicalShift .W64 .EOR (.gpr _) (.gpr _) (.gpr _) .LSL 0 |
    .dataProc1 .W64 .REV (.gpr _) (.gpr _) |
    .addSubShift .W64 .SUBS .xzr (.gpr _) (.gpr _) .LSL 0 |
    .addSubImm .W64 .ADD (.gpr _) (.gpr _) _ false |
    .addSubImm .W64 .SUBS .xzr (.gpr _) _ false |
    .bCond .NE _ | .bCond .CC _ |
    .condSelect .W64 .CSINC (.gpr _) .xzr .xzr .CS |
    .ret (.gpr 30) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Discv5.Model.Closer.Image.arm64Words
  reference := ∀ s final trace, Entry s → Completed s final trace →
    final.readReg64 (.gpr 0) = referenceResult s
  abi := ∀ s final trace, Entry s → Completed s final trace →
    final.pc = continuation s ∧ Preserves s final ∧ final.sp = s.sp
  memorySafety := ∀ s, Entry s →
    (∀ n reached, NativePrefix s n s reached →
      Preserves s reached ∧ reached.status = .Running) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed s read) ∧
      (∀ event ∈ trace, s.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i)))
  termination := ∀ s, Entry s →
    (∃ final trace, Completed s final trace ∧ NativePrefix s trace.length s final ∧ trace.length ≤ 51) ∧
    (∀ n reached, NativePrefix s n s reached → n ≤ 51)
  concurrency := ∀ a b af bf x y, Entry a → Entry b → LeaseAgreement a b →
    Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ af.readReg64 (.gpr 0) = bf.readReg64 (.gpr 0)
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ a b af bf x y, Entry a → Entry b → DisclosedEq a b →
    Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ af.readReg64 (.gpr 0) = bf.readReg64 (.gpr 0)
  timing := (∀ site : Fin 17, admitted instructions[site.val]! = true) ∧
    ∀ model a b af bf x y, Entry a → Entry b → PublicEq a b →
      Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ s n reached, Entry s → NativePrefix s n s reached →
    reached.mem = s.mem ∧ reached.oracleIdx = s.oracleIdx ∧ reached.trace = s.trace

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.Closer.ARM64
