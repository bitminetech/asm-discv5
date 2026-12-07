import Models.Discv5LogDistanceRISCV64Replay

noncomputable section

namespace Discv5.LogDistance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- First arrival at the caller continuation in the fetched Sail instruction model. -/
def Completed (base : Address) (s t : Machine) (events : List Access) : Prop :=
  Retires base s events t ∧ t.regs.get? .PC = some (link s) ∧
    ∀ event ∈ events, event.pc ≠ link s

def Protected (base : Address) (s : Machine) (addr : Address) : Prop :=
  (textRegion base).Contains addr ∨ (byteLoan (pointer s)).Contains addr ∨
    (byteLoan (rightPointer s)).Contains addr

def Granted (mapping : LinuxMapping) (base : Address) (s : Machine) (event : Access) : Prop :=
  (textRegion base).Contains event.pc ∧
    (∀ granule ∈ event.granules, ∀ j < granule.2,
      let addr := granule.1 + BitVec.ofNat 64 j
      (textRegion base).Contains addr ∧ mapping.executable addr) ∧
    ∀ addr, event.data = some addr →
      ((byteLoan (pointer s)).Contains addr ∨ (byteLoan (rightPointer s)).Contains addr) ∧
        mapping.readable addr

def PeerWrites (base : Address) (s : Machine) (writes : List Address) : Prop :=
  ∀ addr ∈ writes, ¬ Protected base s addr

/-- A peer may change memory outside the two input loans and code fetch extent. The OS
maintains the active call's virtual mappings, content, authority and architectural registers
across scheduling. Either input can be shared by concurrent readers. -/
def StableLoan (base : Address) (s : Machine) (left right : LinuxMapping) : Prop :=
  ∀ addr, Protected base s addr → left.byteAt addr = right.byteAt addr

def SameArguments (a b : Machine) : Prop :=
  pointer a = pointer b ∧ rightPointer a = rightPointer b ∧ link a = link b ∧
    a.regs.get? .x2 = b.regs.get? .x2

/-- Both complete IDs are public discovery identifiers derived from public keys (wire.md,
enr.md). This is a caller assumption because both the input scan and the bit-length loop
branch on their values. Code, buffer addresses, stack and return addresses are also public. -/
def SamePublic (left right : LinuxMapping) (a b : Machine) : Prop :=
  SameArguments a b ∧ ∀ i < 32, idByte left (pointer a) i = idByte right (pointer b) i ∧
    idByte left (rightPointer a) i = idByte right (rightPointer b) i

def LeafInstruction : instruction → Prop
  | .ITYPE (_, _, _, .ADDI) => True
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SUB) | .RTYPE (_, _, _, .XOR) => True
  | .LOAD (0, .Regidx 6, .Regidx 6, true, 1) | .LOAD (0, .Regidx 7, .Regidx 7, true, 1) => True
  | .SHIFTIOP (_, _, _, .SLLI) | .SHIFTIOP (_, _, _, .SRLI) => True
  | .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BLTU) => True
  | .JALR (0, .Regidx 1, .Regidx 0) => True
  | _ => False

/-- Each event records an instruction retirement, all fetch granules, and an optional byte
read. The timing claim is for a public cost function on those events. Physical timing needs
evidence that the deployed core and Linux configuration do not introduce dependencies on
unrelated secrets, and requires public placement, scheduling, prediction and memory context.
All branch operands and accessed addresses are public. No timing extension is assumed. -/
def traceCost (latency : Access → Nat) (events : List Access) : Nat :=
  (events.map latency).sum

def requirements : Discv5.Baseline.Requirements where
  image := Image.riscv64Bytes.map UInt8.ofBitVec
  reference :=
    ∀ mapping s base t trace, Entry mapping s base → Completed base s t trace →
      t.regs.get? .x10 = some (BitVec.ofNat 64
        (reference (readNodeId mapping (pointer s)) (readNodeId mapping (rightPointer s))))
  abi :=
    ∀ mapping s base t trace, Entry mapping s base → Completed base s t trace →
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      t.regs.get? .x1 = s.regs.get? .x1 ∧ EnvironmentSame s t
  memorySafety :=
    ∀ mapping s base t trace, Entry mapping s base → Completed base s t trace →
      (∀ event ∈ trace, Granted mapping base s event) ∧ t.mem = s.mem
  termination :=
    ∀ mapping s base, Entry mapping s base →
      ∃ t trace, Completed base s t trace ∧ trace.length ≤ 315 ∧
        ∀ other observations, Completed base s other observations → other = t ∧ observations = trace
  concurrency :=
    (∀ mapping s base t trace writes, Entry mapping s base → Completed base s t trace →
      PeerWrites base s writes → ∀ event ∈ trace,
        (∀ granule ∈ event.granules, ∀ j < granule.2, granule.1 + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr, event.data = some addr → addr ∉ writes)) ∧
    (∀ left right a b base t trace, Entry left a base → Entry right b base → SameArguments a b →
      StableLoan base a left right → Completed base a t trace →
      ∃ u, Completed base b u trace ∧ u.regs.get? .x10 = t.regs.get? .x10 ∧ u.mem = b.mem)
  publicTrace :=
    ∀ left right a b base af bf ta tb, Entry left a base → Entry right b base → SamePublic left right a b →
      Completed base a af ta → Completed base b bf tb → ta = tb
  disclosure :=
    ∀ left right a b base af bf ta tb, Entry left a base → Entry right b base → SamePublic left right a b →
      Completed base a af ta → Completed base b bf tb →
      af.regs.get? .x10 = bf.regs.get? .x10 ∧ af.regs.get? .PC = bf.regs.get? .PC ∧ ta = tb
  timing :=
    ∀ latency left right a b base af bf ta tb, Entry left a base → Entry right b base →
      SamePublic left right a b → Completed base a af ta → Completed base b bf tb →
        traceCost latency ta = traceCost latency tb
  effects :=
    (∀ site ∈ sites, LeafInstruction site.scalar) ∧
    (∀ base s t trace, Retires base s trace t → EnvironmentSame s t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LogDistance.RISCV64
