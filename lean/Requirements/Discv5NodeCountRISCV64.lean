import Models.Discv5NodeCountRISCV64Replay
import Reference.Discv5NodeCount

noncomputable section

namespace Discv5.Requirements.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeCount.RISCV64
open Discv5.Reference.NodeCount
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

def scratchExtent (s : Machine) : Region := ⟨scratch s, 16⟩
def tableExtent (mapping : LinuxMapping) (s : Machine) : Region :=
  ⟨tableBase mapping s, slots * slotSize⟩
def codeExtent (s : Machine) : Region := ⟨pc s, executableExtent⟩

/-- Linux U-mode with a stable ordinary RAM mapping, little-endian data and
compressed instructions. Its 88-byte linked symbol begins at a four-byte
boundary. The final compressed return uses a two-byte granule. The scratch
pointer field and routing metadata have read leases. Writers must serialize
against these leases. State base arithmetic does not wrap and slot addresses
use zero for absence. The ordinary 64-bit loads are naturally aligned in this
layout, and pointer masking, privilege overrides and landing-pad behavior are
excluded by the platform profile. -/
structure Entry (mapping : LinuxMapping) (s : Machine) : Prop where
  environment : ReplayEnvironment mapping s (pc s) (scratchExtent s) (tableExtent mapping s)
  atPC : s.regs.get? .PC = some (pc s)
  scratchRegister : s.regs.get? .x10 = some (scratch s)
  bucketRegister : s.regs.get? .x11 = some (bucket s)
  kindRegister : s.regs.get? .x12 = some (kind s)
  returnRegister : s.regs.get? .x1 = some (link s)
  scratchValid : (scratchExtent s).Valid
  tableValid : (tableExtent mapping s).Valid
  stateOffsetValid : (mappedBytes mapping (scratchRead s) 8).toNat + tableOffset < 2 ^ 64
  scratchAligned : (scratchRead s).toNat % 8 = 0
  tableAligned : (tableBase mapping s).toNat % 8 = 0
  tableNonzero : tableBase mapping s ≠ 0#64
  stackAlign : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : mapping.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset

def Completed (initial final : Machine) (trace : List Observation) : Prop :=
  Replay (pc initial) initial trace final ∧ final.regs.get? .PC = some (link initial)

abbrev ABIResult := Option Address × Option Address × Option Address

def returnValues (s : Machine) : ABIResult :=
  (s.regs.get? .x10, s.regs.get? .x11, s.regs.get? .x12)

def referenceResult (mapping : LinuxMapping) (s : Machine) : ABIResult :=
  let table := tableBase mapping s
  let r := count (slotAt mapping table) (bucket s) (kind s)
  (some (BitVec.ofNat 64 r.count), some (resultAddress table r.free), some (resultAddress table r.oldest))

/-- The routing metadata used for maintenance comprises the table pointer,
state marker, bucket and unsigned insertion timestamp for each slot. These
are admitted public inputs for this helper's architectural trace guarantee,
including the filters and relevant virtual addresses. Key material, packet
data, and all other fields may vary. Callers requiring these routing fields
to remain private need a different implementation. -/
def PublicEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  pc a = pc b ∧ scratch a = scratch b ∧ tableBase mapA a = tableBase mapB b ∧
    bucket a = bucket b ∧ kind a = kind b ∧ link a = link b ∧
    ∀ i < slots, slotAt mapA (tableBase mapA a) i = slotAt mapB (tableBase mapB b) i

/-- With stable code, the comparable state of a peer execution is obtained
by keeping the pointer and routing fields fixed. This permits read-only
overlap or arbitrary changes outside that footprint. -/
def LeaseAgreement (mapA mapB : LinuxMapping) (a b : Machine) : Prop := PublicEq mapA mapB a b

/-- The three return registers are the count, first free slot address and
oldest matching slot address, with zero for absence. The caller protects
any unspecified volatile register values and flags. -/
def DisclosedEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  PublicEq mapA mapB a b ∧ referenceResult mapA a = referenceResult mapB b

def admitted : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .UTYPE (_, _, .LUI) | .RTYPE (_, _, _, .ADD) |
    .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BGEU) |
    .LOAD (_, _, _, true, 1) | .LOAD (_, _, _, false, 8) |
    .JAL (_, .Regidx 0) | .JALR (_, .Regidx 1, .Regidx 0) => true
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

def bound : Nat := 8 + slots * 16 + 3

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.NodeCount.Image.riscv64Bytes
  reference := ∀ mapping s final trace, Entry mapping s → Completed s final trace →
    returnValues final = referenceResult mapping s
  abi := ∀ mapping s final trace, Entry mapping s → Completed s final trace →
    final.regs.get? .PC = some (link s) ∧ Preserves s final
  memorySafety := ∀ mapping s, Entry mapping s →
    (∀ reached trace, Replay (pc s) s trace reached → Preserves s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Observation.data,
        (read.2 = 1 ∨ read.2 = 8) ∧
        authorizes (scratchExtent s) (tableExtent mapping s) read.1 read.2 ∧
        ∀ i < read.2, mapping.readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ trace, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (codeExtent s) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          mapping.executable (fetch.1 + BitVec.ofNat 64 i)))
  termination := ∀ mapping s, Entry mapping s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay (pc s) s trace reached → trace.length ≤ bound)
  concurrency := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    LeaseAgreement mapA mapB a b → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ returnValues af = returnValues bf
  publicTrace := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    PublicEq mapA mapB a b → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    DisclosedEq mapA mapB a b → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ returnValues af = returnValues bf
  timing := (∀ site : Fin 28, admitted (siteAt site).scalar = true) ∧
    ∀ model mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
      PublicEq mapA mapB a b → Completed a af x → Completed b bf y →
      timingCost model x = timingCost model y
  effects := ∀ mapping s reached trace, Entry mapping s → Replay (pc s) s trace reached →
    reached.mem = s.mem ∧ reached.tags = s.tags ∧ reached.sailOutput = s.sailOutput

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.NodeCount.RISCV64
