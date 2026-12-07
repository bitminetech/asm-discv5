import Models.Discv5ZeroRISCV64
import Reference.Discv5Zero

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory patchRAM)

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Retires base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def Granted (layout : Placement) (base : Address) (s : Machine) (event : Access) : Prop :=
  (code base).Contains event.pc ∧
  (∀ granule ∈ event.granules, ∀ i < granule.2,
    let address := granule.1 + BitVec.ofNat 64 i
    (code base).Contains address ∧ layout.executable address) ∧
  ∀ address, event.write = some address → (output s).Contains address ∧ layout.writable address

def Backing (layout : Placement) (s : Machine) (address : Nat) : Prop :=
  ∃ index < (output s).size, address = (layout.physical (pointer s + BitVec.ofNat 64 index)).toNat

def PublicEq (a b : Machine) : Prop :=
  pointer a = pointer b ∧ count a = count b ∧ link a = link b ∧
  a.regs.get? .x2 = b.regs.get? .x2

def PeerAddress (layout : Placement) (ordinary : Address → Prop) (base : Address)
    (s : Machine) (peer : Address) : Prop :=
  ordinary peer ∧
    (∀ a, (code base).Contains a → peer ≠ layout.physical a) ∧
    (∀ a, (output s).Contains a → peer ≠ layout.physical a)

def PeerDisjoint (layout : Placement) (p : Address) (event : Access) : Prop :=
  (∀ g ∈ event.granules, ∀ i < g.2, p ≠ layout.physical (g.1 + BitVec.ofNat 64 i)) ∧
  ∀ a, event.write = some a → p ≠ layout.physical a

/-- RAM grants remain valid during the call and permitted peer activity. This
  public cost model prices each architectural instruction and regular memory
  access by its public addresses. Any physical timing claim requires the OS,
  CPU and memory configuration to conform to that cost model. -/
def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ∀ layout ordinary base s t trace, Entry layout ordinary base s → Completed base s t trace →
    pointer t = returnPointer (pointer s) (count s).toNat ∧
    ∀ a, (output s).Contains a → virtualMemory layout t a =
      reference (virtualMemory layout s) (pointer s) (count s).toNat a
  abi := ∀ layout ordinary base s t trace, Entry layout ordinary base s → Completed base s t trace →
    Kept s t ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ layout ordinary base s t trace, Entry layout ordinary base s → Completed base s t trace →
    (∀ event ∈ trace, Granted layout base s event) ∧ RAMFrame ordinary s t ∧
    (∀ p, ¬Backing layout s p → t.mem[p]? = s.mem[p]?)
  termination := ∀ layout ordinary base s, Entry layout ordinary base s →
    ∃ t trace, Completed base s t trace ∧ trace.length = 5 * (count s).toNat + 2 ∧
      ∀ u other, Completed base s u other → u = t ∧ other = trace
  concurrency := ∀ layout ordinary base s t trace, Entry layout ordinary base s → Completed base s t trace →
    ∀ p byte, PeerAddress layout ordinary base s p →
      (∀ event ∈ trace, PeerDisjoint layout p event) ∧
      ∀ middle head tail, Retires base (link s) s head middle → Retires base (link s) middle tail t →
        Retires base (link s) (patchRAM middle p byte) tail (patchRAM t p byte)
  publicTrace := ∀ layout ordinary base a b af bf ta tb, Entry layout ordinary base a → Entry layout ordinary base b →
    PublicEq a b → Completed base a af ta → Completed base b bf tb → ta = tb
  disclosure := ∀ layout ordinary base a b af bf ta tb, Entry layout ordinary base a → Entry layout ordinary base b →
    PublicEq a b → Completed base a af ta → Completed base b bf tb →
      pointer af = pointer bf ∧ count af = count bf ∧
      ∀ p, (output a).Contains p → virtualMemory layout af p = virtualMemory layout bf p
  timing := ∀ (cost : Access → Nat) layout ordinary base a b af bf ta tb,
    Entry layout ordinary base a → Entry layout ordinary base b → PublicEq a b →
    Completed base a af ta → Completed base b bf tb → (ta.map cost).sum = (tb.map cost).sum
  effects := ∀ layout ordinary base s t trace, Entry layout ordinary base s → Completed base s t trace →
    Kept s t ∧ ∀ a, (code base).Contains a → virtualMemory layout t a = virtualMemory layout s a

end Discv5.Zero.RISCV64
