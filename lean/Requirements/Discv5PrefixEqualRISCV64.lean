import Models.Discv5PrefixEqualRISCV64Replay
import Reference.Discv5PrefixEqual

noncomputable section

namespace Discv5.Requirements.PrefixEqual.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.PrefixEqual.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

def bits (s : Machine) : Nat := (remaining s).toNat
def count (s : Machine) : Nat := Reference.prefixBytes (bits s)
def leftExtent (s : Machine) : Region := ⟨left s, count s⟩
def rightExtent (s : Machine) : Region := ⟨right s, count s⟩
def codeExtent (s : Machine) : Region := ⟨pc s, executableExtent⟩

def DataAuthorized (s : Machine) (address : Address) : Prop :=
  (leftExtent s).Contains address ∨ (rightExtent s).Contains address

/-- Linux uses normal executable text and RAM-backed readable leases for the input.
The symbol's entry is word-aligned. Every fetch remains within the 60-byte
symbol, including the compressed return in its last halfword.
The return is an executable caller site outside this leaf. RV64 compressed instructions are enabled and user pointer
masking and landing-pad state are disabled for this instruction stream.
The caller establishes stable mappings and carries the read leases through
return. No stack storage is accessed by this function. -/
structure Entry (mapping : LinuxMapping) (s : Machine) : Prop where
  environment : ReplayEnvironment mapping s (pc s) (leftExtent s) (rightExtent s)
  atPC : s.regs.get? .PC = some (pc s)
  leftRegister : s.regs.get? .x10 = some (left s)
  rightRegister : s.regs.get? .x11 = some (right s)
  countRegister : s.regs.get? .x12 = some (remaining s)
  returnRegister : s.regs.get? .x1 = some (link s)
  leftValid : (leftExtent s).Valid
  rightValid : (rightExtent s).Valid
  stackAlign : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : mapping.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset

def Completed (initial final : Machine) (trace : List Observation) : Prop :=
  Replay (pc initial) initial trace final ∧ final.regs.get? .PC = some (link initial)

def referenceResult (mapping : LinuxMapping) (s : Machine) : Address :=
  Reference.prefixEqual
    (fun i => mapping.byteAt (left s + BitVec.ofNat 64 i))
    (fun i => mapping.byteAt (right s + BitVec.ofNat 64 i)) (bits s)

def retirementBudget (s : Machine) : Nat :=
  9 * (bits s / 8) + 6 + if bits s % 8 = 0 then 0 else 6

def PublicEq (a b : Machine) : Prop :=
  pc a = pc b ∧ left a = left b ∧ right a = right b ∧ bits a = bits b ∧ link a = link b

def LeaseAgreement (mappingA mappingB : LinuxMapping) (a b : Machine) : Prop :=
  PublicEq a b ∧ ∀ address, DataAuthorized a address → mappingA.byteAt address = mappingB.byteAt address

/-- The caller uses the equality bit as the only ABI output and keeps secret
volatile-register contents within the trusted boundary. Invocation timing,
preparation and use of the result are the caller's obligations. -/
def DisclosedEq (mappingA mappingB : LinuxMapping) (a b : Machine) : Prop :=
  PublicEq a b ∧ referenceResult mappingA a = referenceResult mappingB b

/-- Only simple fixed-form integer operations, byte loads and public
branches and returns occur. The shift count is public. There are no stores, stack operations, atomics or
calls. At the architectural timing level a cost may depend on each fetched
site, fetch width and data address. Physical timing depends on platform
conformance to this model and is not inferred from the Sail instruction
semantics. The scope does not include measured cycles, speculation, device
accesses, or hardware data sampling. -/
def admitted : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .SLTIU) |
    .RTYPE (_, _, _, .XOR) | .RTYPE (_, _, _, .OR) |
    .RTYPE (_, _, _, .SUB) | .RTYPE (_, _, _, .SRL) |
    .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BLTU) => true
  | .LOAD (_, _, _, true, 1) | .JAL (_, .Regidx 0) | .JALR (_, .Regidx 1, .Regidx 0) => true
  | _ => false

structure PublicTiming where
  retire : Address → Nat
  fetch : Address → Nat → Nat
  readByte : Address → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun event =>
    model.retire event.pc +
      (event.fetches.map (fun (a, n) => model.fetch a n)).sum +
      (event.data.map model.readByte).getD 0).sum

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.PrefixEqual.Image.riscv64Bytes
  reference := ∀ mapping initial final trace, Entry mapping initial → Completed initial final trace →
    final.regs.get? .x10 = some (referenceResult mapping initial)
  abi := ∀ mapping initial final trace, Entry mapping initial → Completed initial final trace →
    final.regs.get? .PC = some (link initial) ∧ Preserves initial final
  memorySafety := ∀ mapping initial, Entry mapping initial →
    (∀ reached trace, Replay (pc initial) initial trace reached → Preserves initial reached) ∧
    (∀ final trace, Completed initial final trace →
      trace.filterMap Observation.data = (List.range (count initial)).flatMap
        (fun i => [left initial + BitVec.ofNat 64 i, right initial + BitVec.ofNat 64 i]) ∧
      (∀ address ∈ trace.filterMap Observation.data,
        DataAuthorized initial address ∧ mapping.readable address) ∧
      (∀ observation ∈ trace, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (codeExtent initial) fetch.1 fetch.2 ∧
          ∀ i < fetch.2, mapping.executable (fetch.1 + BitVec.ofNat 64 i)))
  termination := ∀ mapping initial, Entry mapping initial →
    (∃ final trace, Completed initial final trace ∧ trace.length = retirementBudget initial) ∧
    (∀ reached trace, Replay (pc initial) initial trace reached → trace.length ≤ retirementBudget initial)
  concurrency := ∀ mappingA mappingB a b af bf at₁ bt₁, Entry mappingA a → Entry mappingB b →
    LeaseAgreement mappingA mappingB a b → Completed a af at₁ → Completed b bf bt₁ →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.get? .x10 = bf.regs.get? .x10
  publicTrace := ∀ mappingA mappingB a b af bf at₁ bt₁, Entry mappingA a → Entry mappingB b →
    PublicEq a b → Completed a af at₁ → Completed b bf bt₁ → at₁ = bt₁
  disclosure := ∀ mappingA mappingB a b af bf at₁ bt₁, Entry mappingA a → Entry mappingB b →
    DisclosedEq mappingA mappingB a b → Completed a af at₁ → Completed b bf bt₁ →
    at₁ = bt₁ ∧ af.regs.get? .x10 = bf.regs.get? .x10 ∧ af.mem = a.mem ∧ bf.mem = b.mem
  timing := (∀ site : Fin 20, admitted (siteAt site).scalar = true) ∧
    ∀ model mappingA mappingB a b af bf at₁ bt₁, Entry mappingA a → Entry mappingB b →
      PublicEq a b → Completed a af at₁ → Completed b bf bt₁ → timingCost model at₁ = timingCost model bt₁
  effects := ∀ mapping initial reached trace, Entry mapping initial → Replay (pc initial) initial trace reached →
    reached.mem = initial.mem ∧ reached.tags = initial.tags ∧ reached.sailOutput = initial.sailOutput

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.PrefixEqual.RISCV64
