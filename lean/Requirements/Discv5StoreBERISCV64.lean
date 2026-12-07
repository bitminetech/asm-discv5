import Models.Discv5StoreBERISCV64Replay
import Reference.Discv5StoreBE

namespace Discv5.StoreBE.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def output (s : Machine) : Region := ⟨pointer s, (count s).toNat⟩
def codeRegion (base : Address) : Region := ⟨base, 24⟩

/-- RV64GC / LP64D Linux user-mode entry. The loader fixes the linked
instructions and their bytes. The caller owns a writable virtual byte loan
and its physical backing through first return. The stable mapping grant
requires injective backing within the output and disjoint physical backing
for the output and all executable bytes in the function. It forbids an output
alias of the executable image, independently of the virtual address test.
The OS/board grants ordinary RAM and stable page tables with no device
effects. Page tables and translation metadata are stable outside ordinary
backing that peers and the leaf may write. -/
structure Entry (layout : Placement) (base : Address) (s : Machine) : Prop where
  loaded : CodeLoaded layout base s
  atEntry : s.regs.get? .PC = some base
  outputRegister : s.regs.get? .x10 = some (pointer s)
  valueRegister : s.regs.get? .x11 = some (inputValue s)
  lengthRegister : s.regs.get? .x12 = some (count s)
  linkRegister : s.regs.get? .x1 = some (link s)
  length : (output s).size ≤ 8
  imageFit : (codeRegion base).Valid
  outputFit : (output s).Valid
  virtualDisjoint : (codeRegion base).Disjoint (output s)
  codeAligned : base.toNat % 4 = 0
  stack : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  linkAligned : Sail.BitVec.access (link s) 0 = 0#1
  linkExecutable : layout.executable (link s)
  returnOutside : ¬(codeRegion base).Contains (link s)
  ram : LinuxBoundary layout s (codeRegion base) (output s)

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
  length : (count a).toNat = (count b).toNat
  stack : a.regs.get? .x2 = b.regs.get? .x2
  link : link a = link b

def disclosed (s : Machine) : Nat := (inputValue s).toNat % 256 ^ (output s).size

/-- The permitted physical backing of the logical output loan. -/
def outputBacking (layout : Placement) (s : Machine) (physical : Nat) : Prop :=
  ∃ i, i < (output s).size ∧ physical = (layout.physical (pointer s + BitVec.ofNat 64 i)).toNat

def applyPhysicalWrites (s : Machine) (writes : List (Address × BitVec 8)) : Machine :=
  writes.foldl (fun m write => patchRAM m write.1 write.2) s

/-- The target charges time by the public retired fetch and data-address
trace under a fixed public context. Deployment must attest this timing
profile for the ordinary RAM and selected RV64 implementation; it is beyond
the functional Sail model and generic RV64GC instruction conformance. No
additional constant-time hardware extension is assumed. -/
def modeledTime (charge : Access → Nat) (trace : List Access) : Nat := (trace.map charge).sum

def requirements : Requirements where
  image := Image.riscv64.toList
  reference := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    ∀ i : Fin (output s).size, virtualMemory layout t (pointer s + BitVec.ofNat 64 i.val) =
      (ethlibEncode (inputValue s) (output s).size)[i.val]'(by simp [i.isLt])
  abi := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    Kept s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    (∀ event ∈ trace, ∀ g ∈ event.granules, Span (codeRegion base) g.1 g.2 ∧
      ∀ j, j < g.2 → layout.executable (g.1 + BitVec.ofNat 64 j)) ∧
    (∀ addr ∈ trace.filterMap Access.write, (output s).Contains addr ∧ layout.writable addr) ∧
    (∀ physical, ¬outputBacking layout s physical → t.mem[physical]? = s.mem[physical]?) ∧
    RAMFrame layout.ordinary s t
  termination := ∀ layout base s, Entry layout base s →
    (∃ t trace, Call base s t trace ∧ trace.length = 6 * (output s).size + 3) ∧
    (∀ t trace, Call base s t trace → trace.length = 6 * (output s).size + 3 ∧ trace.length ≤ 51)
  concurrency := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    (∀ writes, (∀ w ∈ writes, layout.ordinary w.1 ∧ ¬outputBacking layout s w.1.toNat) →
      (outputMemory layout (applyPhysicalWrites s writes) (pointer s) (encode (inputValue s) (output s).size)).mem =
        (applyPhysicalWrites t writes).mem) ∧
    (∀ mid before after, Retires base s before mid → Retires base mid after t →
      trace = before ++ after →
      ∀ peer byte, layout.ordinary peer → (∀ a, (codeRegion base).Contains a → layout.physical a ≠ peer) →
        ¬outputBacking layout s peer.toNat →
        Retires base (patchRAM mid peer byte) after (patchRAM t peer byte))
  publicTrace := ∀ layout base a b a' b' left right, Entry layout base a → Entry layout base b →
    SamePublic a b → Call base a a' left → Call base b b' right →
    left = right ∧ a'.regs.get? .PC = b'.regs.get? .PC
  disclosure := ∀ layout base a b a' b' left right, Entry layout base a → Entry layout base b →
    SamePublic a b → disclosed a = disclosed b → Call base a a' left → Call base b b' right →
    ∀ i : Fin (output a).size,
      virtualMemory layout a' (pointer a + BitVec.ofNat 64 i.val) =
      virtualMemory layout b' (pointer b + BitVec.ofNat 64 i.val)
  timing := ∀ charge layout base a b a' b' left right, Entry layout base a → Entry layout base b →
    SamePublic a b → Call base a a' left → Call base b b' right →
    modeledTime charge left = modeledTime charge right
  effects := ∀ layout base s t trace, Entry layout base s → Call base s t trace →
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.choiceState = s.choiceState ∧
    (∀ a, (codeRegion base).Contains a → virtualMemory layout t a = virtualMemory layout s a)

end Discv5.StoreBE.RISCV64
