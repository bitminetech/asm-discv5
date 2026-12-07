import Models.Discv5CloserRISCV64Replay
import Reference.Discv5Closer

noncomputable section

namespace Discv5.Requirements.Closer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.Closer.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

def leftExtent (s : Machine) : Region := ⟨left s, 32⟩
def rightExtent (s : Machine) : Region := ⟨right s, 32⟩
def targetExtent (s : Machine) : Region := ⟨target s, 32⟩
def codeExtent (s : Machine) : Region := ⟨pc s, executableExtent⟩

/-- The Linux U-mode boundary provides stable ordinary RAM for the three
readable 32-byte inputs. They may alias. The word-aligned leaf has 58 bytes;
the loader grants two more executable bytes because an aligned compressed
return fetch reads four. The caller supplies an aligned stack and an executable
continuation. The profile enables compressed instructions and excludes pointer
masking, privilege overrides and landing-pad state for this instruction stream. -/
structure Entry (mapping : LinuxMapping) (s : Machine) : Prop where
  environment : ReplayEnvironment mapping s (pc s) (leftExtent s) (rightExtent s) (targetExtent s)
  codeAlign : (pc s).toNat % entryAlignment = 0
  atPC : s.regs.get? .PC = some (pc s)
  leftRegister : s.regs.get? .x10 = some (left s)
  rightRegister : s.regs.get? .x11 = some (right s)
  targetRegister : s.regs.get? .x12 = some (target s)
  returnRegister : s.regs.get? .x1 = some (link s)
  leftValid : (leftExtent s).Valid
  rightValid : (rightExtent s).Valid
  targetValid : (targetExtent s).Valid
  stackAlign : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : mapping.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset

def Completed (initial final : Machine) (trace : List Observation) : Prop :=
  Replay (pc initial) initial trace final ∧ final.regs.get? .PC = some (link initial)

def referenceResult (mapping : LinuxMapping) (s : Machine) : Address :=
  Reference.Closer.compare
    (Reference.Closer.pack (fun i => mapping.byteAt (left s + BitVec.ofNat 64 i)) 0 32)
    (Reference.Closer.pack (fun i => mapping.byteAt (right s + BitVec.ofNat 64 i)) 0 32)
    (Reference.Closer.pack (fun i => mapping.byteAt (target s + BitVec.ofNat 64 i)) 0 32)

/-- The two candidate IDs derive from public keys and are public operands of
candidate ordering. The lookup target bytes can remain private. Its base
address, candidate bases, entry and return link are public. -/
def PublicEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  pc a = pc b ∧ left a = left b ∧ right a = right b ∧ target a = target b ∧ link a = link b ∧
    ∀ i < 32, mapA.byteAt (left a + BitVec.ofNat 64 i) = mapB.byteAt (left b + BitVec.ofNat 64 i) ∧
      mapA.byteAt (right a + BitVec.ofNat 64 i) = mapB.byteAt (right b + BitVec.ofNat 64 i)

def LeaseAgreement (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  PublicEq mapA mapB a b ∧ ∀ i < 32,
    mapA.byteAt (target a + BitVec.ofNat 64 i) = mapB.byteAt (target b + BitVec.ofNat 64 i)

/-- The caller observes the ordering bit and keeps volatile registers with
masked operand values private. Preparation, invocation timing and use of the
result remain the caller's confidentiality obligations. -/
def DisclosedEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  PublicEq mapA mapB a b ∧ referenceResult mapA a = referenceResult mapB b

def admitted : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .XOR) |
    .RTYPE (_, _, _, .SLTU) | .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BLTU) |
    .LOAD (_, _, _, true, 1) | .JALR (_, .Regidx 1, .Regidx 0) => true
  | _ => false

/-- The architectural timing model charges the fetched site, access width and
read address. Neither branch uses a secret predicate. A physical timing claim
requires platform conformance to this profile for ordinary RAM and the admitted
fixed-form integer operations. Speculation, interrupts and hardware sampling
are outside this timing model. -/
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
  image := Discv5.Model.Closer.Image.riscv64Bytes
  reference := ∀ mapping s final trace, Entry mapping s → Completed s final trace →
    final.regs.get? .x10 = some (referenceResult mapping s)
  abi := ∀ mapping s final trace, Entry mapping s → Completed s final trace →
    final.regs.get? .PC = some (link s) ∧ Preserves s final
  memorySafety := ∀ mapping s, Entry mapping s →
    (∀ reached trace, Replay (pc s) s trace reached → Preserves s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ address ∈ trace.filterMap Observation.data,
        authorized (leftExtent s) (rightExtent s) (targetExtent s) address ∧ mapping.readable address) ∧
      (∀ observation ∈ trace, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (codeExtent s) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          mapping.executable (fetch.1 + BitVec.ofNat 64 i)))
  termination := ∀ mapping s, Entry mapping s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ 387) ∧
    (∀ reached trace, Replay (pc s) s trace reached → trace.length ≤ 387)
  concurrency := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    LeaseAgreement mapA mapB a b → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.get? .x10 = bf.regs.get? .x10
  publicTrace := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    PublicEq mapA mapB a b → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    DisclosedEq mapA mapB a b → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.get? .x10 = bf.regs.get? .x10
  timing := (∀ site : Fin 17, admitted (siteAt site).scalar = true) ∧
    ∀ model mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
      PublicEq mapA mapB a b → Completed a af x → Completed b bf y →
      timingCost model x = timingCost model y
  effects := ∀ mapping s reached trace, Entry mapping s → Replay (pc s) s trace reached →
    reached.mem = s.mem ∧ reached.tags = s.tags ∧ reached.sailOutput = s.sailOutput

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.Closer.RISCV64
