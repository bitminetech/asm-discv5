import Models.Discv5LoadBERISCV64Replay
import Reference.Discv5LoadBE

noncomputable section

namespace Discv5.LoadBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def Completed (base : Address) (initial final : Machine) (trace : List Access) : Prop :=
  Retires base initial trace final ∧ final.regs.get? .PC = some (link initial) ∧
    ∀ event ∈ trace, event.pc ≠ link initial

def Granted (mapping : LinuxMapping) (base : Address) (initial : Machine) (n : Nat)
    (event : Access) : Prop :=
  (textRegion base).Contains event.pc ∧
    (∀ granule ∈ event.granules, ∀ i < granule.2,
      let address := granule.1 + BitVec.ofNat 64 i
      (textRegion base).Contains address ∧ mapping.executable address) ∧
    (∀ address, event.data = some address →
      (byteLoan (pointer initial) n).Contains address ∧ mapping.readable address)

def PeerWrites (base : Address) (initial : Machine) (n : Nat) (writes : List Address) : Prop :=
  ∀ address ∈ writes, ¬ (textRegion base).Contains address ∧ ¬ (byteLoan (pointer initial) n).Contains address

/-- Code, byte pointer, byte count, ABI stack and link are public. The complete loaded byte
sequence is authorized for return to the caller. The caller controls preparation, invocation
timing and subsequent use of that value. Other registers and unrelated memory are uninvolved. -/
def SamePublic (a b : Machine) : Prop :=
  pointer a = pointer b ∧ link a = link b ∧ a.regs.get? .x2 = b.regs.get? .x2

/-- Authorization constrains the projected bytes, not the virtual-to-physical addresses.
The OS maintains stable mappings, ownership and permissions across scheduling. Read-only
invocations may share their loans, and a peer may change memory outside those loans. -/
def StableLoan (base : Address) (initial : Machine) (n : Nat) (a b : LinuxMapping) : Prop :=
  ∀ address, (textRegion base).Contains address ∨ (byteLoan (pointer initial) n).Contains address →
    a.byteAt address = b.byteAt address

/-- The selected Sail handlers are register math, branches, one unsigned byte load, and a
return. They cannot store bytes, use the stack, perform an OS operation or allocate memory. -/
def LeafInstruction : instruction → Prop
  | .ITYPE (_, _, _, .ADDI) => True
  | .BTYPE (_, _, _, .BEQ) => True
  | .LOAD (_, _, _, true, 1) => True
  | .SHIFTIOP (_, _, _, .SLLI) => True
  | .RTYPE (_, _, _, .OR) | .RTYPE (_, _, _, .ADD) => True
  | .JAL (_, .Regidx 0) | .JALR (_, .Regidx 1, .Regidx 0) => True
  | _ => False

/-- The modeled cost is indexed only by public instruction/fetch addresses and an optional
one-byte read address. For any physical timing claim, the platform must substantiate that
these fixed integer operations and ordinary loads have no secret-value latency and that
public memory context and scheduling determine the remaining costs. The CBZ expansion
tests only the public length. No optional data-independent-latency extension is assumed. -/
def traceCost (latency : Access → Nat) (trace : List Access) : Nat :=
  (trace.map latency).sum

def requirements : Discv5.Baseline.Requirements where
  image := Image.riscv64Bytes.map UInt8.ofBitVec
  reference :=
    ∀ mapping initial base n final trace, Entry mapping initial base n →
      Completed base initial final trace →
      (pointer final).toNat = reference (inputBytes mapping (pointer initial) n) ∧
        ScratchResult initial final (inputBytes mapping (pointer initial) n)
  abi :=
    ∀ mapping initial base n final trace, Entry mapping initial base n →
      Completed base initial final trace →
      final.regs.get? .PC = some (link initial) ∧ final.regs.get? .x2 = initial.regs.get? .x2 ∧
      final.regs.get? .x1 = initial.regs.get? .x1 ∧ EnvironmentSame initial final
  memorySafety :=
    ∀ mapping initial base n final trace, Entry mapping initial base n →
      Completed base initial final trace →
      (∀ event ∈ trace, Granted mapping base initial n event) ∧ final.mem = initial.mem
  termination :=
    ∀ mapping initial base n, Entry mapping initial base n →
      ∃ final trace, Completed base initial final trace ∧ trace.length = 7 * n + 4 ∧
        trace.length ≤ 60 ∧
        (∀ alternate observations, Completed base initial alternate observations →
          alternate = final ∧ observations = trace)
  concurrency :=
    (∀ mapping initial base n final trace writes, Entry mapping initial base n →
      Completed base initial final trace → PeerWrites base initial n writes →
      ∀ event ∈ trace,
        (∀ granule ∈ event.granules, ∀ i < granule.2, granule.1 + BitVec.ofNat 64 i ∉ writes) ∧
        (∀ address, event.data = some address → address ∉ writes)) ∧
    (∀ m other initial alternative base n final trace,
      Entry m initial base n → Entry other alternative base n → SamePublic initial alternative →
      StableLoan base initial n m other → Completed base initial final trace →
      ∃ alternativeFinal, Completed base alternative alternativeFinal trace ∧
        pointer alternativeFinal = pointer final ∧ alternativeFinal.mem = alternative.mem)
  publicTrace :=
    ∀ left right a b base n af bf ta tb, Entry left a base n → Entry right b base n →
      SamePublic a b → Completed base a af ta → Completed base b bf tb → ta = tb
  disclosure :=
    ∀ left right a b base n af bf ta tb, Entry left a base n → Entry right b base n →
      SamePublic a b → inputBytes left (pointer a) n = inputBytes right (pointer b) n →
      Completed base a af ta → Completed base b bf tb →
      pointer af = pointer bf ∧ af.regs.get? .x11 = bf.regs.get? .x11 ∧
        af.regs.get? .x5 = bf.regs.get? .x5 ∧
        (if n = 0 then af.regs.get? .x6 = a.regs.get? .x6 ∧ bf.regs.get? .x6 = b.regs.get? .x6
          else af.regs.get? .x6 = bf.regs.get? .x6) ∧
        af.regs.get? .PC = bf.regs.get? .PC ∧ ta = tb
  timing :=
    ∀ latency left right a b base n af bf ta tb, Entry left a base n → Entry right b base n →
      SamePublic a b → Completed base a af ta → Completed base b bf tb →
      traceCost latency ta = traceCost latency tb
  effects :=
    (∀ site ∈ sites, LeafInstruction site.scalar) ∧
    (∀ base initial middle headTrace, Retires base initial headTrace middle → EnvironmentSame initial middle)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LoadBE.RISCV64
