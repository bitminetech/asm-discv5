import Models.Discv5PrefixEqualX86_64Trace
import Proofs.Baseline
import Reference.Discv5PrefixEqual

namespace Discv5.Requirements.PrefixEqual.X86_64

open X86 Discv5.Baseline Discv5.Model.PrefixEqual.X86_64
open Discv5.Model.PrefixEqual

def left (s : Cpu) : Address := s.regs.rdi
def right (s : Cpu) : Address := s.regs.rsi
def stack (s : Cpu) : Address := s.regs.rsp
def bits (s : Cpu) : Nat := s.regs.rdx.toNat
def count (s : Cpu) : Nat := Reference.prefixBytes (bits s)
def returnPC (s : Cpu) : Address := s.mem.readSize .q (stack s)

def leftExtent (s : Cpu) : Region := ⟨left s, count s⟩
def rightExtent (s : Cpu) : Region := ⟨right s, count s⟩
def stackExtent (s : Cpu) : Region := ⟨stack s, 8⟩
def codeExtent (s : Cpu) : Region := ⟨s.rip, Image.x86_64Bytes.length⟩

/-- The x86 model's memory is total. The caller and loader separately establish
normal readable and executable mappings, including canonical addresses,
and keep mappings, code, leased inputs, and the caller's stack word stable
through return. No extra stack frame or writable borrow is needed. -/
structure Authority where
  read : Address → Prop
  exec : Address → Prop

def DataAuthorized (s : Cpu) (a : Address) : Prop :=
  (leftExtent s).Contains a ∨ (rightExtent s).Contains a

def Readable (authority : Authority) (extent : Region) : Prop :=
  ∀ a, extent.Contains a → authority.read a ∧ canonical a = true

def Executable (authority : Authority) (extent : Region) : Prop :=
  ∀ a, extent.Contains a → authority.exec a ∧ canonical a = true

structure Entry (authority : Authority) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  codeExtentValid : (codeExtent s).Valid
  codeExecutable : Executable authority (codeExtent s)
  running : s.ms = none
  leftExtentValid : (leftExtent s).Valid
  rightExtentValid : (rightExtent s).Valid
  leftReadable : Readable authority (leftExtent s)
  rightReadable : Readable authority (rightExtent s)
  stackExtentValid : (stackExtent s).Valid
  stackReadable : Readable authority (stackExtent s)
  stackAligned : (stack s).toNat % 16 = 8
  directionClear : s.flags.df = false
  returnCanonical : canonical (returnPC s) = true
  returnExecutable : authority.exec (returnPC s)
  returnOutside : ∀ site : Fin 24, returnPC s ≠ sitePC s.rip site

def Completed (initial final : Cpu) (sites : List (Fin 24)) : Prop :=
  Replay initial.rip initial sites final ∧ final.rip = returnPC initial

def referenceResult (s : Cpu) : Address :=
  Reference.prefixEqual
    (fun i => s.mem.read (left s + BitVec.ofNat 64 i))
    (fun i => s.mem.read (right s + BitVec.ofNat 64 i)) (bits s)

def retirementBudget (s : Cpu) : Nat :=
  10 * (bits s / 8) + 9 + if bits s % 8 = 0 then 0 else 7

def SavedRegisters (a b : Cpu) : Prop :=
  b.regs.rbx = a.regs.rbx ∧ b.regs.rbp = a.regs.rbp ∧ b.regs.r12 = a.regs.r12 ∧
    b.regs.r13 = a.regs.r13 ∧ b.regs.r14 = a.regs.r14 ∧ b.regs.r15 = a.regs.r15

def StableMachineState (a b : Cpu) : Prop :=
  b.mem = a.mem ∧ b.flags.df = a.flags.df ∧ b.xmm = a.xmm ∧ b.mmx = a.mmx ∧
    b.mxcsr = a.mxcsr ∧ b.fsBase = a.fsBase ∧ b.gsBase = a.gsBase ∧
    b.oracle.bits = a.oracle.bits

def PublicEq (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ left a = left b ∧ right a = right b ∧ bits a = bits b ∧
    stack a = stack b ∧ returnPC a = returnPC b

def LeaseAgreement (a b : Cpu) : Prop :=
  PublicEq a b ∧ ∀ address, DataAuthorized a address → a.mem.read address = b.mem.read address

/-- The caller's ABI observation consists of the equality result, unchanged
nonvolatile state, and public control and access observations. The caller
must not expose secret-derived values left in volatile registers or flags
and must invoke and use the comparison under the declared disclosure. -/
def DisclosedEq (a b : Cpu) : Prop :=
  PublicEq a b ∧ referenceResult a = referenceResult b

def ReadAllowed (authority : Authority) (s : Cpu) : DataRead → Prop
  | .inputByte address => DataAuthorized s address ∧ authority.read address ∧ canonical address = true
  | .returnWord address => address = stack s ∧ ∀ i < 8,
      (stackExtent s).Contains (address + BitVec.ofNat 64 i) ∧
      authority.read (address + BitVec.ofNat 64 i) ∧ canonical (address + BitVec.ofNat 64 i) = true

/-- Instruction forms admitted by the architectural timing and effects model.
Branches and the shift count derive from the public bit count. For SHR the
model admits a register-only shift with an operand-independent cost at each
public count. Loads and return are charged from their public addresses. -/
def admitted : Op → Bool
  | .bin .xor .d (.reg _) (.reg _) | .bin .test .q (.reg _) (.reg _) |
    .bin .test .d (.reg _) (.reg _) | .bin .or .d (.reg _) (.reg _) |
    .un .inc .q (.reg _) | .bin .cmp .q (.reg _) (.imm _) |
    .mov .d (.reg _) (.imm _) | .bin .sub .q (.reg _) (.imm _) |
    .bin .sub .d (.reg _) (.reg _) | .shift .shr .d (.reg .rax) .cl |
    .setcc .e (.reg _) => true
  | .movx .zero .d .b _ (.mem _) |
    .jcc .e _ | .jcc .b _ | .jmp (.rel _) | .ret => true
  | _ => false

/-- A public-control and address-based timing profile. Applying the result to
physical time trusts platform conformance for the classified instruction forms.
Speculative execution, interrupts, and other unobserved hardware effects are
outside this model. -/
structure PublicTiming where
  execute : Address → Nat
  read : DataRead → Nat

def timingCost (model : PublicTiming) (s : Cpu) (trace : List (Fin 24)) : Nat :=
  (trace.map (fun site => model.execute (sitePC s.rip site))).sum +
    ((dataReads s trace).map model.read).sum

def requirements : Discv5.Baseline.Requirements where
  image := Image.x86_64Bytes
  reference := ∀ authority initial final trace, Entry authority initial → Completed initial final trace →
    final.regs.rax = referenceResult initial
  abi := ∀ authority initial final trace, Entry authority initial → Completed initial final trace →
    final.rip = returnPC initial ∧
      final.regs.rsp = stack initial + 8#64 ∧ SavedRegisters initial final ∧
      StableMachineState initial final
  memorySafety := ∀ authority initial, Entry authority initial →
    (∀ reached trace, Replay initial.rip initial trace reached →
      reached.mem = initial.mem ∧ reached.ms = none) ∧
    (∀ final trace, Completed initial final trace →
      dataReads initial trace = expectedReads (left initial) (right initial) (stack initial) (count initial) ∧
      (∀ read ∈ dataReads initial trace, ReadAllowed authority initial read) ∧
      (∀ site ∈ trace, ∀ i < (instructionAt site).len,
        (codeExtent initial).Contains (sitePC initial.rip site + BitVec.ofNat 64 i) ∧
          authority.exec (sitePC initial.rip site + BitVec.ofNat 64 i) ∧
          canonical (sitePC initial.rip site + BitVec.ofNat 64 i) = true))
  termination := ∀ authority initial, Entry authority initial →
    (∃ final trace, Completed initial final trace ∧ trace.length = retirementBudget initial) ∧
    (∀ reached trace, Replay initial.rip initial trace reached → trace.length ≤ retirementBudget initial)
  concurrency := ∀ authorityA authorityB a b af bf at₁ bt₁,
    Entry authorityA a → Entry authorityB b → LeaseAgreement a b →
    Completed a af at₁ → Completed b bf bt₁ →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.rax = bf.regs.rax
  publicTrace := ∀ authorityA authorityB a b af bf at₁ bt₁,
    Entry authorityA a → Entry authorityB b → PublicEq a b →
    Completed a af at₁ → Completed b bf bt₁ → at₁ = bt₁ ∧ dataReads a at₁ = dataReads b bt₁
  disclosure := ∀ authorityA authorityB a b af bf at₁ bt₁,
    Entry authorityA a → Entry authorityB b → DisclosedEq a b →
    Completed a af at₁ → Completed b bf bt₁ →
    at₁ = bt₁ ∧ dataReads a at₁ = dataReads b bt₁ ∧
      af.regs.rax = bf.regs.rax ∧ af.mem = a.mem ∧ bf.mem = b.mem
  timing := (∀ site : Fin 24, admitted (instructionAt site).op = true) ∧
    ∀ model authorityA authorityB a b af bf at₁ bt₁,
      Entry authorityA a → Entry authorityB b → PublicEq a b →
      Completed a af at₁ → Completed b bf bt₁ → timingCost model a at₁ = timingCost model b bt₁
  effects := ∀ authority initial reached trace, Entry authority initial →
    Replay initial.rip initial trace reached → StableMachineState initial reached

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.PrefixEqual.X86_64
