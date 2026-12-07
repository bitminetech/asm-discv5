import Models.Discv5NodeRemoveRISCV64Memory

noncomputable section

namespace Discv5.Requirements.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeRemove.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)
open Discv5.Reference.NodeCount (slots slotSize)
open Discv5.Reference.NodeRemove (stores Store)

def codeExtent (s : Machine) : Region := ⟨pc s, executableExtent⟩

def nodeIndex (place : Placement) (s : Machine) : Nat :=
  ((removed s).toNat - (tableBase (place.mapping s) s).toNat) / slotSize

/-- Linux U-mode ordinary little-endian RAM, stable translation, Zca and no
Zicfilp landing-pad mode. The caller holds an exclusive routing-table loan
and stable shared reads of call context. Virtual aliases to writable table
backing are excluded from live code and context. Each aligned word store has
contiguous ordinary physical backing. Linked instructions occupy 110 bytes.
The final compressed return consumes two bytes from its aligned four-byte
fetch granule, which requires a 112-byte executable grant. -/
structure Entry (place : Placement) (s : Machine) : Prop where
  call : CallEntry place s (nodeIndex place s)
  stateOffsetValid : (mappedBytes (place.mapping s) (scratchRead s) 8).toNat + 2096 < 2^64
  stackAlign : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnExecutable : place.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset

def referenceWrites (place : Placement) (s : Machine) : List Store :=
  stores (inputData place s) (tableBase (place.mapping s) s) (nodeIndex place s) (currentTime place s)

def Completed (s final : Machine) (trace : List Observation) : Prop :=
  Replay (pc s) s trace final ∧ final.regs.get? .PC = some (link s)

/-- Routing fields and their addresses are public. Call time is disclosed
through the specified word store when there is a promotion. Unspecified
temporary registers are protected by the caller. -/
def PublicEq (p q : Placement) (a b : Machine) : Prop :=
  pc a = pc b ∧ scratch a = scratch b ∧ removed a = removed b ∧
    tableBase (p.mapping a) a = tableBase (q.mapping b) b ∧ link a = link b ∧
    ∀ i < slots, inputData p a i = inputData q b i

def LeaseAgreement (p q : Placement) (a b : Machine) : Prop :=
  PublicEq p q a b ∧ currentTime p a = currentTime q b

def DisclosedEq (p q : Placement) (a b : Machine) : Prop :=
  PublicEq p q a b ∧ referenceWrites p a = referenceWrites q b

def Allowed (place : Placement) (s : Machine) : Access → Prop
  | .read address width =>
    (width = 1 ∨ width = 8) ∧
      authorizes (contextRegion s) (tableRegion place s) address width ∧
      ∀ j < width, place.readable (address + BitVec.ofNat 64 j)
  | .write address width =>
    (width = 1 ∨ width = 8) ∧ Span (tableRegion place s) address width ∧
      ∀ j < width, place.writable (address + BitVec.ofNat 64 j)

def admitted : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .UTYPE (_, _, .LUI) | .RTYPE (_, _, _, .ADD) |
    .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BLTU) |
    .LOAD (_, _, _, true, 1) | .LOAD (_, _, _, false, 8) |
    .STORE (_, _, _, 1) | .STORE (_, _, _, 8) | .JALR (_, .Regidx 1, .Regidx 0) => true
  | _ => false

/-- Architectural cost charges the retired instruction address and public
fetch and data accesses. Physical timing requires an ordinary-RAM platform
whose costs for these scalar operations are independent of their operand
values in the public starting environment. Speculation, asynchronous events,
and peer-dependent contention are outside the observed cost model. -/
structure PublicTiming where
  retire : Address → Nat
  fetch : Address → Nat → Nat
  access : Access → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun event =>
    model.retire event.pc + (event.fetches.map (fun (a, n) => model.fetch a n)).sum +
      (event.data.map model.access).getD 0).sum

def bound : Nat := 5 + 6 + slots * 14 + 8

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.NodeRemove.Image.riscv64Bytes
  reference := ∀ place s final trace, Entry place s → Completed s final trace →
    final.mem = ((referenceWrites place s).foldl (applyStore place) s).mem
  abi := ∀ place s final trace, Entry place s → Completed s final trace →
    final.regs.get? .PC = some (link s) ∧ Preserves s final
  memorySafety := ∀ place s, Entry place s →
    (∀ reached trace, Replay (pc s) s trace reached → Stable place (tableRegion place s) s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ access ∈ trace.filterMap Observation.data, Allowed place s access) ∧
      (∀ event ∈ trace, ∀ packet ∈ event.fetches,
        Span (codeExtent s) packet.1 packet.2 ∧ ∀ i < packet.2,
          place.executable (packet.1 + BitVec.ofNat 64 i)))
  termination := ∀ place s, Entry place s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay (pc s) s trace reached → trace.length ≤ bound)
  concurrency := ∀ p q a b af bf x y, Entry p a → Entry q b → LeaseAgreement p q a b →
    Completed a af x → Completed b bf y →
    referenceWrites p a = referenceWrites q b ∧ x = y ∧
      af.mem = ((referenceWrites p a).foldl (applyStore p) a).mem ∧
      bf.mem = ((referenceWrites q b).foldl (applyStore q) b).mem
  publicTrace := ∀ p q a b af bf x y, Entry p a → Entry q b → PublicEq p q a b →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ p q a b af bf x y, Entry p a → Entry q b → DisclosedEq p q a b →
    Completed a af x → Completed b bf y →
    x = y ∧ af.mem = ((referenceWrites p a).foldl (applyStore p) a).mem ∧
      bf.mem = ((referenceWrites q b).foldl (applyStore q) b).mem
  timing := (∀ site : Fin 32, admitted (siteAt site).scalar = true) ∧
    ∀ model p q a b af bf x y, Entry p a → Entry q b → PublicEq p q a b →
      Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ place s reached trace, Entry place s → Replay (pc s) s trace reached →
    RAMFrame (owned place (tableRegion place s)) s reached ∧
      reached.tags = s.tags ∧ reached.sailOutput = s.sailOutput

end Discv5.Requirements.NodeRemove.RISCV64
