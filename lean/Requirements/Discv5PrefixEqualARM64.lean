import Models.Discv5PrefixEqualARM64Trace
import Models.Discv5ByteEqualARM64
import Proofs.Baseline
import Reference.Discv5PrefixEqual

namespace Discv5.Requirements.PrefixEqual.ARM64

open Arm64 Discv5.Baseline Discv5.Model.PrefixEqual.ARM64
open Discv5.Model.PrefixEqual
open Discv5.Model.ByteEqual.ARM64 (readable)

def left (s : State) : Address := s.regs.read 0#5
def right (s : State) : Address := s.regs.read 1#5
def bits (s : State) : Nat := (s.regs.read 2#5).toNat
def count (s : State) : Nat := Reference.prefixBytes (bits s)
def returnPC (s : State) : Address := s.regs.read 30#5

def leftExtent (s : State) : Region := ⟨left s, count s⟩
def rightExtent (s : State) : Region := ⟨right s, count s⟩
def codeExtent (s : State) : Region := ⟨s.pc, Image.arm64Words.length * 4⟩

def authorized (s : State) (a : Address) : Prop :=
  (leftExtent s).Contains a ∨ (rightExtent s).Contains a

/-- The loader binds the leaf's linked bytes to executable memory. The caller
provides the AAPCS64 entry and leases both readable input ranges through return.
The ranges may overlap, including complete aliasing, and zero bytes require no
data mapping. The platform keeps executable mappings and borrowed bytes stable
during the invocation. The model has neither a callee stack access nor an
environment operation in this leaf. -/
structure Entry (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  codeExtentValid : (codeExtent s).Valid
  running : s.status = .Running
  leftExtentValid : (leftExtent s).Valid
  rightExtentValid : (rightExtent s).Valid
  leftReadable : readable s.mem (left s) (count s)
  rightReadable : readable s.mem (right s) (count s)
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  returnOutside : ∀ site : Fin 20, returnPC s ≠ s.pc + BitVec.ofNat 64 (4 * site.val)

/-- The native relation stops before executing the caller's continuation. -/
inductive NativePrefix (initial : State) : Nat → State → State → Prop
  | done (s : State) : NativePrefix initial 0 s s
  | step {n : Nat} {s next final : State}
      (inside : s.pc ≠ returnPC initial)
      (retired : Step (program initial.pc) s next)
      (tail : NativePrefix initial n next final) :
      NativePrefix initial (n + 1) s final

def Completed (initial final : State) (trace : List Observation) : Prop :=
  Replay initial.pc initial trace final ∧ final.pc = returnPC initial

def referenceResult (s : State) : Address :=
  Reference.prefixEqual
    (fun i => s.mem.read8 (left s + BitVec.ofNat 64 i))
    (fun i => s.mem.read8 (right s + BitVec.ofNat 64 i)) (bits s)

def retirementBudget (s : State) : Nat :=
  8 * (bits s / 8) + 7 + if bits s % 8 = 0 then 0 else 7

/-- Branch origin, relocated entry, length, read bases and continuation are
public. Input bytes and the contents of clobberable registers may be secret. -/
def PublicEq (a b : State) : Prop :=
  a.pc = b.pc ∧ left a = left b ∧ right a = right b ∧ bits a = bits b ∧
    returnPC a = returnPC b

/-- Allowed concurrent callers may share either input region. Updates outside
the current leases may affect unrelated thread state or memory. Each active
call retains its executable image and readable mappings, and the environment
may not write leased bytes until every reader has returned. -/
def LeaseAgreement (a b : State) : Prop :=
  PublicEq a b ∧ ∀ address, authorized a address → a.mem.read8 address = b.mem.read8 address

inductive InstructionClass where
  | scalar
  | byteRead
  | control
  deriving DecidableEq

/-- Only leaf operations supported by the target timing model. The scalar
operations use no variable-length arithmetic or table lookup. LDRB reads one
byte at an observed public address. The branches, shift count, and RET use public
control state in this program. No approved class has stores, stack operations,
system calls, or calls to another function. -/
def instructionClass : Instr → Option InstructionClass
  | .moveWide .W64 .MOVZ (.gpr _) _ _ => some .scalar
  | .logicalShift .W32 .EOR (.gpr _) (.gpr _) (.gpr _) .LSL 0 => some .scalar
  | .logicalShift .W32 .ORR (.gpr _) (.gpr _) (.gpr _) .LSL 0 => some .scalar
  | .logicalShift .W32 .ORR (.gpr _) .xzr .xzr .LSL 0 => some .scalar
  | .addSubImm .W64 .SUB (.gpr _) (.gpr _) _ false => some .scalar
  | .addSubImm .W64 .SUBS .xzr (.gpr _) _ false => some .scalar
  | .addSubImm .W32 .SUBS .xzr (.gpr _) _ false => some .scalar
  | .addSubShift .W64 .SUB (.gpr _) (.gpr _) (.gpr _) .LSL 0 => some .scalar
  | .dataProc2 .W32 .LSRV (.gpr _) (.gpr _) (.gpr _) => some .scalar
  | .condSelect .W64 .CSINC (.gpr _) .xzr .xzr .NE => some .scalar
  | .cbz .W64 false (.gpr _) _ | .bCond .CC _ | .b _ => some .control
  | .ret (.gpr register) => if register = 30#5 then some .control else none
  | .ldr .W32 .B8 false (.gpr _) (.PostIndex (.gpr source) stride) =>
    if (source = 0#5 ∨ source = 1#5) ∧ stride = 1#64 then some .byteRead else none
  | .ldr .W32 .B8 false (.gpr _) (.Offset (.gpr source) offset) =>
    if (source = 0#5 ∨ source = 1#5) ∧ offset = 0#64 then some .byteRead else none
  | _ => none

/-- This target's architectural timing model admits public instruction- and
address-specific costs. Any physical claim additionally trusts platform
conformance for these instruction forms. It does not assume FEAT_DIT or a
particular cycle latency, nor model data-sensitive power, speculation,
interrupts, or other unobserved microarchitectural effects. -/
structure PublicTiming where
  fetchAndExecute : Address → Nat
  readByte : Address → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, address) =>
    model.fetchAndExecute pc + (address.map model.readByte).getD 0).sum

/-- The caller accepts X0 as the only ABI output. The caller must keep
potentially secret X3–X6 and NZCV contents within the trusted boundary,
preserve secret-independent preparation and invocation, and use the equality
result according to the declared disclosure. The callee leaves memory
unchanged, including caller-owned resources and unused stack memory. -/
def DisclosedEq (a b : State) : Prop :=
  PublicEq a b ∧ referenceResult a = referenceResult b

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Image.arm64Words
  reference := ∀ initial final trace, Entry initial → Completed initial final trace →
    final.regs.read 0#5 = referenceResult initial
  abi := ∀ initial final trace, Entry initial → Completed initial final trace →
    final.pc = returnPC initial ∧ Preserves initial final ∧ final.sp = initial.sp
  memorySafety := ∀ initial, Entry initial →
    (∀ n reached, NativePrefix initial n initial reached →
      reached.mem = initial.mem ∧ reached.sp = initial.sp ∧ reached.status = .Running) ∧
    (∀ final trace, Completed initial final trace →
      trace.filterMap Prod.snd = (List.range (count initial)).flatMap
        (fun i => [left initial + BitVec.ofNat 64 i, right initial + BitVec.ofNat 64 i]) ∧
      (∀ address ∈ trace.filterMap Prod.snd,
        authorized initial address ∧ initial.mem.canRead address 1 = true) ∧
      (∀ event ∈ trace, initial.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (codeExtent initial).Contains (event.1 + BitVec.ofNat 64 i)))
  termination := ∀ initial, Entry initial →
    (∃ final trace, Completed initial final trace ∧
      NativePrefix initial trace.length initial final ∧ trace.length = retirementBudget initial) ∧
    (∀ n reached, NativePrefix initial n initial reached → n ≤ retirementBudget initial)
  concurrency := ∀ a b af bf at₁ bt₁, Entry a → Entry b → LeaseAgreement a b →
    Completed a af at₁ → Completed b bf bt₁ →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.read 0#5 = bf.regs.read 0#5
  publicTrace := ∀ a b af bf at₁ bt₁, Entry a → Entry b → PublicEq a b →
    Completed a af at₁ → Completed b bf bt₁ → at₁ = bt₁
  disclosure := ∀ a b af bf at₁ bt₁, Entry a → Entry b → DisclosedEq a b →
    Completed a af at₁ → Completed b bf bt₁ →
    at₁ = bt₁ ∧ af.regs.read 0#5 = bf.regs.read 0#5 ∧ af.mem = a.mem ∧ bf.mem = b.mem
  timing :=
    (∀ site : Fin 20, (instructionClass instructions[site.val]!).isSome = true) ∧
    ∀ model a b af bf at₁ bt₁, Entry a → Entry b → PublicEq a b →
      Completed a af at₁ → Completed b bf bt₁ → timingCost model at₁ = timingCost model bt₁
  effects := ∀ initial n reached, Entry initial → NativePrefix initial n initial reached →
    reached.mem = initial.mem ∧ reached.oracleIdx = initial.oracleIdx ∧ reached.trace = initial.trace

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.PrefixEqual.ARM64
