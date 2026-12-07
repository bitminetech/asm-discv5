import Models.Discv5MsgFieldRISCV64Replay
import Reference.Discv5MsgField

noncomputable section

namespace Discv5.Requirements.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.MsgField.RISCV64
open Discv5.Reference.MsgField
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

def headerExtent (s : Machine) : Region := ⟨header s, headerSize⟩
def recordExtent (mapping : LinuxMapping) (s : Machine) (layout : Layout) : Region :=
  ⟨tableBase mapping s, recordSize * layout.records⟩
def codeExtent (s : Machine) : Region := ⟨pc s, executableExtent⟩

/-- A successfully decoded list in the StepScratch Items buffer. The layout
describes immediate-child subtrees independently of the requested index.
A stable Linux U-mode ordinary RAM lease covers the header and records.
Their aligned eight-byte reads and the four-byte-aligned executable image
use the pinned Sail translation and fetch rules. The measured 52-byte
symbol covers both compressed returns' fetch granules. -/
structure Entry (mapping : LinuxMapping) (s : Machine) (layout : Layout) : Prop where
  environment : ReplayEnvironment mapping s (pc s) (headerExtent s) (recordExtent mapping s layout)
  atPC : s.regs.get? .PC = some (pc s)
  scratchRegister : s.regs.get? .x10 = some (scratch s)
  indexRegister : s.regs.get? .x11 = some (argument s)
  returnRegister : s.regs.get? .x1 = some (link s)
  stackAlign : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : mapping.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset
  scratchValid : (scratch s).toNat + itemsOffset + headerSize + recordSize * capacity ≤ 2 ^ 64
  headerAligned : (header s).toNat % 8 = 0
  headerValid : (headerExtent s).Valid
  recordsValid : (recordExtent mapping s layout).Valid
  layoutValid : layout.Valid
  offsetAtLeastHeader : headerSize ≤ (relativeRecords mapping s).toNat
  offsetAligned : (relativeRecords mapping s).toNat % 8 = 0
  dataFits : (relativeRecords mapping s).toNat + recordSize * layout.records ≤ (mappedBytes mapping (header s) 8).toNat
  availableSize : (mappedBytes mapping (header s) 8).toNat ≤ headerSize + recordSize * capacity
  recordCount : mappedBytes mapping (header s + 16#64) 8 = BitVec.ofNat 64 layout.records
  rootIsList : mappedBytes mapping (tableBase mapping s) 8 = 2#64
  rootCount : subtreeCount mapping (tableBase mapping s) 0 = BitVec.ofNat 64 layout.records
  childCounts : EncodedTail (subtreeCount mapping (tableBase mapping s)) 1 layout.childSpans

def Completed (initial final : Machine) (trace : List Observation) : Prop :=
  Replay (pc initial) initial trace final ∧ final.regs.get? .PC = some (link initial)

/-- Structural layout, requested index, bases and continuation are public for
this access. The branch and read schedule reveals the number of skipped
subtrees and their record offsets. Plaintext payload values and all other
record fields remain outside the observable footprint. The caller keeps
unspecified scratch registers and flags private. -/
def PublicEq (mapA mapB : LinuxMapping) (a b : Machine) (la lb : Layout) : Prop :=
  pc a = pc b ∧ header a = header b ∧ tableBase mapA a = tableBase mapB b ∧
    argument a = argument b ∧ link a = link b ∧ la = lb

def LeaseAgreement (mapA mapB : LinuxMapping) (a b : Machine) (la lb : Layout) : Prop := PublicEq mapA mapB a b la lb

def referenceResult (mapping : LinuxMapping) (s : Machine) (layout : Layout) : Address :=
  result (tableBase mapping s) layout (argument s)

def DisclosedEq (mapA mapB : LinuxMapping) (a b : Machine) (la lb : Layout) : Prop :=
  PublicEq mapA mapB a b la lb ∧ referenceResult mapA a la = referenceResult mapB b lb

def admitted : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .UTYPE (_, _, .LUI) | .RTYPE (_, _, _, .ADD) |
    .SHIFTIOP (5, _, _, .SLLI) | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BGEU) |
    .LOAD (_, _, _, false, 8) | .JAL (_, .Regidx 0) | .JALR (_, .Regidx 1, .Regidx 0) => true
  | _ => false

/-- Architectural timing charges the public retired site, width and ordinary
RAM fetch and data addresses. Platform conformance for those fixed-form scalar
operations and ordinary RAM is required for physical timing. Scheduling
interference, speculation, hardware sampling and asynchronous effects are
outside this model. -/
structure PublicTiming where
  retire : Address → Nat
  fetch : Address → Nat → Nat
  read : Address → Nat → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun event =>
    model.retire event.pc +
      (event.fetches.map (fun (a, n) => model.fetch a n)).sum +
      (event.data.map (fun (a, n) => model.read a n)).getD 0).sum

def bound : Nat := 7 + capacity * 8 + 6

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.MsgField.Image.riscv64Bytes
  reference := ∀ mapping s (children : List EthLib.Serialization.Rlp.Item) final trace, Entry mapping s (Layout.ofChildren children) → Completed s final trace →
    final.regs.get? .x10 = some (ethlibAddress (tableBase mapping s) (.list children) (argument s))
  abi := ∀ mapping s layout final trace, Entry mapping s layout → Completed s final trace →
    final.regs.get? .PC = some (link s) ∧ Preserves s final
  memorySafety := ∀ mapping s layout, Entry mapping s layout →
    (∀ reached trace, Replay (pc s) s trace reached → Preserves s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Observation.data,
        read.2 = 8 ∧ authorizes (headerExtent s) (recordExtent mapping s layout) read.1 read.2 ∧
        ∀ i < read.2, mapping.readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ trace, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (codeExtent s) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          mapping.executable (fetch.1 + BitVec.ofNat 64 i)))
  termination := ∀ mapping s layout, Entry mapping s layout →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay (pc s) s trace reached → trace.length ≤ bound)
  concurrency := ∀ mapA mapB a b la lb af bf x y, Entry mapA a la → Entry mapB b lb →
    LeaseAgreement mapA mapB a b la lb → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ af.regs.get? .x10 = bf.regs.get? .x10
  publicTrace := ∀ mapA mapB a b la lb af bf x y, Entry mapA a la → Entry mapB b lb →
    PublicEq mapA mapB a b la lb → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ mapA mapB a b la lb af bf x y, Entry mapA a la → Entry mapB b lb →
    DisclosedEq mapA mapB a b la lb → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.get? .x10 = bf.regs.get? .x10
  timing := (∀ site : Fin 19, admitted (siteAt site).scalar = true) ∧
    ∀ model mapA mapB a b la lb af bf x y, Entry mapA a la → Entry mapB b lb →
      PublicEq mapA mapB a b la lb → Completed a af x → Completed b bf y →
      timingCost model x = timingCost model y
  effects := ∀ mapping s layout reached trace, Entry mapping s layout → Replay (pc s) s trace reached →
    reached.mem = s.mem ∧ reached.tags = s.tags ∧ reached.sailOutput = s.sailOutput

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.MsgField.RISCV64
