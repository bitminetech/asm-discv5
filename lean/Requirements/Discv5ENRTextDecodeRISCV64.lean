import Proofs.Discv5ENRTextDecodeRISCV64TraceGrants

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

def byteImage : List UInt8 := Image.strictRISCV64Bytes.map (fun byte => UInt8.ofNat byte.toNat)

def architecturalAccesses (event : PublicAccess) : List (Address × Nat) :=
  fetchGranules event ++ event.read.toList ++ event.write.toList

/-- Stable mappings of the exact public fetch and data granules. RV64 user
mappings are ordinary RAM, compressed and integer multiply instructions are
enabled, landing pads are disabled, and no interrupt reenters this call.
The caller provides the exclusive 112-byte private frame and disjoint
input and output ByteList windows. Each individually aligned native
granule has contiguous physical backing. -/
structure Entry (p : Placement) (s : Machine) (base input output link : Address) : Prop
    extends PlatformEntry p s base input output link where
  contiguous : ∀ ev ∈ publicTrace (PublicInputs.ofCall p s base input output link),
    ∀ access ∈ architecturalAccesses ev, ∀ i < access.2,
      p.physical (access.1 + BitVec.ofNat 64 i) = p.physical access.1 + BitVec.ofNat 64 i

def LeasedAddress (p : Placement) (s : Machine) (base input output address : Address) : Prop :=
  (textRegion base).Contains address ∨ (inputRegion p s input).Contains address ∨
    (outputRegion p s output).Contains address ∨ (scratchRegion s).Contains address

/-- A peer may write ordinary physical bytes outside the caller-owned read,
write, scratch, and executable windows. This covers aliases through another
virtual mapping as well as peers sharing the caller's virtual addresses. -/
def PeerWrites (p : Placement) (s : Machine) (base input output : Address) (writes : List Address) : Prop :=
  ∀ physical ∈ writes, ∀ va, LeasedAddress p s base input output va → physical ≠ p.physical va

def resultOfCall (p : Placement) (s : Machine) (input output : Address) : Result :=
  ethLibReference (textBytes p s input) (capacityWord p s output).toNat

/-- Architectural control and address observations omit the values in private
spill slots. The cost function represents a fixed, public translation,
cache, predictor, and scheduling context, with instruction and memory costs
independent of the omitted register values. -/
def traceCost (cost : PublicAccess → Nat) (events : List PublicAccess) : Nat :=
  (events.map cost).sum

def requirements : Requirements where
  image := byteImage
  reference := ∀ p s t base input output link events,
    Entry p s base input output link → Completed base link s t events →
      t.regs.get? .x10 = some (resultOfCall p s input output).status ∧
      t.mem = callerMemory p (spilled p s base 13).mem output (resultOfCall p s input output)
  abi := ∀ p s t base input output link events,
    Entry p s base input output link → Completed base link s t events →
      t.regs.get? .PC = some link ∧ t.regs.get? .x2 = some (stackPointer s) ∧ SavedPreserved s t ∧
      t.regs.get? .x3 = s.regs.get? .x3 ∧ t.regs.get? .x4 = s.regs.get? .x4 ∧
      t.regs.get? .cur_privilege = some .User
  memorySafety := ∀ p s t base input output link events,
    Entry p s base input output link → Completed base link s t events →
      TraceGranted p s base input output events ∧
      ∀ address, ¬ StackByte p s address → ¬ ResultByte p output address (resultOfCall p s input output) →
        t.mem[address.toNat]? = s.mem[address.toNat]?
  termination := ∀ p s base input output link,
    Entry p s base input output link →
      ∃ t events, Completed base link s t events ∧ events.length ≤ 44 * (textBytes p s input).length + 100 ∧
        ∀ other trace, Completed base link s other trace → other = t ∧ trace = events
  concurrency := ∀ p s t base input output link events writes,
    Entry p s base input output link → Completed base link s t events → PeerWrites p s base input output writes →
      ∀ ev ∈ events, ∀ access ∈ architecturalAccesses ev, ∀ i < access.2, ∀ w ∈ writes,
        p.physical access.1 + BitVec.ofNat 64 i ≠ w
  publicTrace := ∀ p q s t s' t' base input output link base' input' output' link' events events',
    Entry p s base input output link → Entry q s' base' input' output' link' →
    PublicInputs.ofCall p s base input output link = PublicInputs.ofCall q s' base' input' output' link' →
    Completed base link s t events → Completed base' link' s' t' events' → events = events'
  disclosure := ∀ p q s t s' t' base input output link base' input' output' link' events events',
    Entry p s base input output link → Entry q s' base' input' output' link' →
    PublicInputs.ofCall p s base input output link = PublicInputs.ofCall q s' base' input' output' link' →
    Completed base link s t events → Completed base' link' s' t' events' →
      events = events' ∧ t.regs.get? .PC = t'.regs.get? .PC ∧ t.regs.get? .x10 = t'.regs.get? .x10 ∧
      resultOfCall p s input output = resultOfCall q s' input' output'
  timing := ∀ cost p q s t s' t' base input output link base' input' output' link' events events',
    Entry p s base input output link → Entry q s' base' input' output' link' →
    PublicInputs.ofCall p s base input output link = PublicInputs.ofCall q s' base' input' output' link' →
    Completed base link s t events → Completed base' link' s' t' events' →
      traceCost cost events = traceCost cost events'
  effects := (∀ i : Fin 144, leafInstruction (siteAt i).scalar = true) ∧
    (∀ p s t base input output link events, Entry p s base input output link →
      Completed base link s t events → RamFrame p s t output)

abbrev EqualStatement := Equal requirements

end Discv5.ENRTextDecode.RISCV64
