import Models.Discv5CopyRISCV64Replay
import Reference.Discv5Copy

namespace Discv5.Copy.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def output (s : Machine) : Region := ⟨pointer s, (count s).toNat⟩
def input (s : Machine) : Region := ⟨sourcePointer s, (count s).toNat⟩
def codeRegion (base : Address) : Region := ⟨base, 20⟩

/-- RV64GC / LP64D Linux user-mode entry. The loader fixes the linked
instructions and their bytes. The caller owns a writable virtual byte loan
and its physical backing through first return. The source stays readable and
stable and has disjoint virtual and physical backing from that output. The stable mapping grant
requires injective backing within the output and disjoint physical backing
for the output and all executable bytes in the function. It forbids an output
alias of the executable image, independently of the virtual address test.
The OS/board grants ordinary RAM and stable page tables with no device
effects. Metadata lives outside ordinary backing, whose byte writes the
caller may own. The lease requires metadata agreement at each native step. -/
structure Entry (layout : Placement) (base : Address) (s : Machine) : Prop where
  loaded : CodeLoaded layout base s
  atEntry : s.regs.get? .PC = some base
  outputRegister : s.regs.get? .x10 = some (pointer s)
  sourceRegister : s.regs.get? .x11 = some (sourcePointer s)
  lengthRegister : s.regs.get? .x12 = some (count s)
  linkRegister : s.regs.get? .x1 = some (link s)
  imageFit : (codeRegion base).Valid
  inputFit : (input s).Valid
  bufferDisjoint : (input s).Disjoint (output s)
  outputFit : (output s).Valid
  virtualDisjoint : (codeRegion base).Disjoint (output s)
  codeAligned : base.toNat % 4 = 0
  stack : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  linkAligned : Sail.BitVec.access (link s) 0 = 0#1
  linkExecutable : layout.executable (link s)
  returnOutside : ¬(codeRegion base).Contains (link s)
  ram : LinuxBoundary layout s (codeRegion base) (input s) (output s)

/-- First arrival at the caller's continuation, traced through Sail fetch,
decode, and retirement. -/
structure Call (base : Address) (s t : Machine) (trace : List Access) : Prop where
  retires : Retires base s trace t
  returns : t.regs.get? .PC = some (link s)
  first : ∀ event ∈ trace, event.pc ≠ link s

/-- Pointer, length, return address, and stack pointer are public. Register
contents containing input or volatile scratch remain private after return. -/
structure SamePublic (a b : Machine) : Prop where
  pointer : pointer a = pointer b
  source : sourcePointer a = sourcePointer b
  length : (count a).toNat = (count b).toNat
  stack : a.regs.get? .x2 = b.regs.get? .x2
  link : link a = link b

def disclosed (layout : Placement) (s : Machine) : List (BitVec 8) :=
  inputBytes layout s (input s).size (sourcePointer s)

def outputBacking (layout : Placement) (s : Machine) (physical : Nat) : Prop :=
  ∃ i, i < (output s).size ∧ physical = (layout.physical (pointer s + BitVec.ofNat 64 i)).toNat

/-- The selected core and ordinary RAM execute this instruction trace with
latency dependent only on the observations and a fixed public context. The
deployment must attest that profile independently of RV64GC ISA conformance.
The Sail model supplies functionality and retirement, and this theorem
compares costs for every function of the public observations. -/
def modeledTime (charge : Access → Nat) (trace : List Access) : Nat := (trace.map charge).sum

def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    inputBytes layout t (output s).size (pointer s) = reference (disclosed layout s) ∧
      t.regs.get? .x10 = some (pointer s + count s)
  abi := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    Kept s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    (∀ event ∈ trace, ∀ g ∈ event.granules, Span (codeRegion base) g.1 g.2 ∧
      ∀ j, j < g.2 → layout.executable (g.1 + BitVec.ofNat 64 j)) ∧
    (∀ addr ∈ trace.filterMap Access.read, (input s).Contains addr ∧ layout.readable addr) ∧
    (∀ addr ∈ trace.filterMap Access.write, (output s).Contains addr ∧ layout.writable addr) ∧
    (∀ physical, ¬outputBacking layout s physical → t.mem[physical]? = s.mem[physical]?) ∧
    RAMFrame layout.ordinary s t
  termination := ∀ layout base s, Entry layout base s →
    (∃ t trace, Call base s t trace ∧ trace.length = 7 * (output s).size + 2) ∧
    (∀ t trace, Call base s t trace → trace.length = 7 * (output s).size + 2) ∧
    (∀ t trace, Retires base s trace t → trace.length ≤ 7 * (output s).size + 2)
  concurrency := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    ∀ mid before after, Retires base s before mid → Retires base mid after t →
    trace = before ++ after →
    ∀ peer byte, layout.ordinary peer → (∀ a, (codeRegion base).Contains a → layout.physical a ≠ peer) →
      (∀ a, (input s).Contains a → layout.physical a ≠ peer) →
      ¬outputBacking layout s peer.toNat →
      Retires base (Discv5.StoreBE.RISCV64.patchRAM mid peer byte) after
        (Discv5.StoreBE.RISCV64.patchRAM t peer byte)
  publicTrace := ∀ layout base a b a' b' left right, Entry layout base a → Entry layout base b →
    SamePublic a b → Call base a a' left → Call base b b' right →
    left = right ∧ a'.regs.get? .PC = b'.regs.get? .PC
  disclosure := ∀ layout base a b a' b' left right, Entry layout base a → Entry layout base b →
    SamePublic a b → disclosed layout a = disclosed layout b → Call base a a' left → Call base b b' right →
    inputBytes layout a' (output a).size (pointer a) = inputBytes layout b' (output b).size (pointer b)
  timing := ∀ charge layout base a b a' b' left right, Entry layout base a → Entry layout base b →
    SamePublic a b → Call base a a' left → Call base b b' right →
    modeledTime charge left = modeledTime charge right
  effects := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.choiceState = s.choiceState ∧
      t.cycleCount = s.cycleCount ∧ t.regs.get? .cur_privilege = s.regs.get? .cur_privilege

end Discv5.Copy.RISCV64
