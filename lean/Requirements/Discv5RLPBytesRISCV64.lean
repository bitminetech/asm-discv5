import Models.Discv5RLPBytesRISCV64Replay

noncomputable section

namespace Discv5.RLPBytes.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Copy.RISCV64 (Placement virtualMemory outputMemory)

def Completed (layout : Placement) (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Retires layout base s trace t ∧ t.regs.get? .PC = some (link s) ∧
    ∀ ev ∈ trace, ev.pc ≠ link s

def Granted (layout : Placement) (base : Address) (s : Machine) (ev : Access) : Prop :=
  (textRegion base).Contains ev.pc ∧
    (∀ granule ∈ ev.granules, Span (textRegion base) granule.1 granule.2 ∧
      ∀ j < granule.2, layout.executable (granule.1 + BitVec.ofNat 64 j)) ∧
    (∀ addr, ev.read = some addr → (input s).Contains addr ∧ layout.readable addr) ∧
    ∀ addr byte, ev.write = some (addr, byte) → (output layout s).Contains addr ∧ layout.writable addr

def OutputBacking (layout : Placement) (s : Machine) (physical : Nat) : Prop :=
  ∃ i < (output layout s).size, physical = (layout.physical (pointer s + BitVec.ofNat 64 i)).toNat

/-- Peer writes must stay in ordinary RAM and outside the code and output physical backing.
The Linux boundary requires stable translation metadata outside ordinary RAM. The output loan
is exclusive, and physical aliases of the code are excluded by the caller's grant. -/
def PeerWrites (layout : Placement) (base : Address) (s : Machine) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, layout.ordinary w.1 ∧ ¬ OutputBacking layout s w.1.toNat ∧
    (∀ addr, (textRegion base).Contains addr → layout.physical addr ≠ w.1) ∧
    ∀ addr, (input s).Contains addr → layout.physical addr ≠ w.1

def applyPhysicalWrites (m : Machine) (writes : List (Address × BitVec 8)) : Machine :=
  writes.foldl (fun memory change => patchRAM memory change.1 change.2) m

/-- The source byte string and its length are public through the encoding. This includes
the literal singleton branch. Placement, input and output addresses, stack and continuation
are public. The caller keeps the input backing stable for the duration of the call. -/
def SamePublic (layout : Placement) (a b : Machine) : Prop :=
  pointer a = pointer b ∧ source a = source b ∧ inputValue a = inputValue b ∧
    dataBytes layout a = dataBytes layout b ∧ link a = link b ∧ a.regs.get? .x2 = b.regs.get? .x2

/-- An event cost may depend on the exact public fetch granules and optional byte write.
A physical timing claim additionally needs deployment evidence for ordinary RAM, public
translation, prediction, scheduling and memory context, and independence from unrelated
secret state. No optional timing extension or special integer latency is assumed. -/
def traceCost (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def LeafInstruction : instruction → Prop
  | .ITYPE (_, _, _, .ADDI) => True
  | .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BGEU) | .BTYPE (_, _, _, .BLTU) | .BTYPE (_, _, _, .BEQ) => True
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SRL) => True
  | .SHIFTIOP (_, _, _, .SRLI) | .SHIFTIOP (_, _, _, .SLLI) => True
  | .STORE (0, .Regidx 5, .Regidx 10, 1) | .STORE (0, .Regidx 6, .Regidx 10, 1) | .STORE (0, .Regidx 28, .Regidx 10, 1) => True
  | .JALR (0, .Regidx 1, .Regidx 0) | .JAL (_, .Regidx 0) => True
  | .LOAD (0, .Regidx 11, .Regidx 5, true, 1) => True
  | _ => False

def requirements : Requirements where
  image := Image.riscv64Bytes.map UInt8.ofBitVec
  reference :=
    ∀ layout s base t trace, Entry layout s base → Completed layout base s t trace →
      ∃ bytes, ethlibEncode (dataBytes layout s) = .ok bytes ∧
        t.mem = (outputMemory layout s (pointer s) bytes).mem ∧
        t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 bytes.length)
  abi :=
    ∀ layout s base t trace, Entry layout s base → Completed layout base s t trace →
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
        t.regs.get? .x1 = s.regs.get? .x1 ∧ Kept s t
  memorySafety :=
    ∀ layout s base t trace, Entry layout s base → Completed layout base s t trace →
      (∀ ev ∈ trace, Granted layout base s ev) ∧
        (∀ physical, ¬ OutputBacking layout s physical → t.mem[physical]? = s.mem[physical]?) ∧
        RAMFrame layout.ordinary s t
  termination :=
    ∀ layout s base, Entry layout s base → ∃ t trace, Completed layout base s t trace ∧ trace.length ≤ 79 + 7 * (inputValue s).toNat ∧
      ∀ other observations, Completed layout base s other observations → other = t ∧ observations = trace
  concurrency :=
    (∀ layout s base t trace writes, Entry layout s base → Completed layout base s t trace →
      PeerWrites layout base s writes → ∀ ev ∈ trace,
        (∀ g ∈ ev.granules, ∀ j < g.2, ∀ w ∈ writes, layout.physical (g.1 + BitVec.ofNat 64 j) ≠ w.1) ∧
        (∀ addr, ev.read = some addr → ∀ w ∈ writes, layout.physical addr ≠ w.1) ∧
        (∀ addr byte, ev.write = some (addr, byte) → ∀ w ∈ writes, layout.physical addr ≠ w.1)) ∧
    (∀ layout s base t trace writes, Entry layout s base → Completed layout base s t trace →
      PeerWrites layout base s writes →
      (outputMemory layout (applyPhysicalWrites s writes) (pointer s) (result layout s)).mem =
        (applyPhysicalWrites t writes).mem)
  publicTrace :=
    ∀ layout base a b af bf ta tb, Entry layout a base → Entry layout b base → SamePublic layout a b →
      Completed layout base a af ta → Completed layout base b bf tb → ta = tb
  disclosure :=
    ∀ layout base a b af bf ta tb, Entry layout a base → Entry layout b base → SamePublic layout a b →
      Completed layout base a af ta → Completed layout base b bf tb →
        ta = tb ∧ af.regs.get? .PC = bf.regs.get? .PC ∧ af.regs.get? .x10 = bf.regs.get? .x10 ∧
        ∀ i < (output layout a).size, virtualMemory layout af (pointer a + BitVec.ofNat 64 i) =
          virtualMemory layout bf (pointer b + BitVec.ofNat 64 i)
  timing :=
    ∀ cost layout base a b af bf ta tb, Entry layout a base → Entry layout b base → SamePublic layout a b →
      Completed layout base a af ta → Completed layout base b bf tb → traceCost cost ta = traceCost cost tb
  effects :=
    (∀ site ∈ sites, LeafInstruction site.scalar) ∧
    (∀ layout base s t trace, Retires layout base s trace t → Kept s t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.RLPBytes.RISCV64
