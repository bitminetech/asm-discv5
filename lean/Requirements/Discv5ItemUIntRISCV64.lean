import Reference.Discv5ItemUIntEthLib
import Models.Discv5ItemUIntRISCV64Replay

noncomputable section

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Copy.RISCV64 (Placement codeView)

def Completed (_layout : Placement) (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Retires base s trace t ∧ t.regs.get? .PC = some (link s) ∧
    ∀ ev ∈ trace, ev.pc ≠ link s


def Granted (layout : Placement) (base : Address) (s : Machine) (ev : Access) : Prop :=
  (textRegion base).Contains ev.pc ∧
    (∀ granule ∈ ev.granules, Span (textRegion base) granule.1 granule.2 ∧
      ∀ j < granule.2, layout.executable (granule.1 + BitVec.ofNat 64 j)) ∧
    ∀ addr width, ev.read = some (addr, width) → DataGranted layout s addr width ∧
      ∀ j < width, layout.readable (addr + BitVec.ofNat 64 j)

/-- Stable input loans are expressed in physical backing so aliases cannot make a
peer write race with an instruction fetch or data read. Peer writers operate only
on ordinary RAM. Their writable region excludes translation metadata. -/
def PeerWrites (layout : Placement) (base : Address) (s : Machine) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, layout.ordinary w.1 ∧
    (∀ a, (textRegion base).Contains a → layout.physical a ≠ w.1) ∧
    (∀ a width, DataGranted layout s a width → ∀ j < width,
      layout.physical (a + BitVec.ofNat 64 j) ≠ w.1)

def applyPhysicalWrites (m : Machine) (writes : List (Address × BitVec 8)) : Machine :=
  writes.foldl (fun memory change => patchRAM memory change.1 change.2) m

/-- The parser owns the authenticated message data. The parsed descriptor address
and metadata, accessible payload, scratch, continuation, and SP are public under
this contract. Fields rejected before access do not have to agree. -/
def SamePublic (layout : Placement) (a b : Machine) : Prop :=
  scratch a = scratch b ∧ item a = item b ∧ link a = link b ∧ a.regs.get? .x2 = b.regs.get? .x2 ∧
  (item a ≠ 0#64 → kind layout a = kind layout b) ∧
  (item a ≠ 0#64 → kind layout a = 1#64 → length layout a = length layout b) ∧
  (parsedBytes layout a → payloadOffset layout a = payloadOffset layout b ∧ payload layout a = payload layout b)

/-- An event-cost model depends on the public fetch/read footprint. Deployment
must establish ordinary RAM and public translation, cache, and scheduling context
and independence from unrelated secrets for any physical timing claim. -/
def traceCost (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def LeafInstruction : instruction → Prop
  | .ITYPE (_, _, _, .ADDI) => True
  | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BLTU) => True
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .OR) => True
  | .SHIFTIOP (8, .Regidx 10, .Regidx 10, .SLLI) | .UTYPE (2, .Regidx 17, .LUI) => True
  | .LOAD (0, .Regidx 12, .Regidx 5, false, 8) | .LOAD (16, .Regidx 12, .Regidx 6, false, 8) |
    .LOAD (8, .Regidx 12, .Regidx 7, false, 8) | .LOAD (0, .Regidx 28, .Regidx 29, true, 1) => True
  | .JALR (0, .Regidx 1, .Regidx 0) => True
  | _ => False

def ethlibResult (layout : Placement) (s : Machine) : Option Address :=
  ethlibReference
    (if item s = 0#64 then none else some ⟨kind layout s, length layout s, payload layout s⟩)

def ethlibValue (layout : Placement) (s : Machine) : Address :=
  if item s = 0#64 ∨ kind layout s ≠ 1#64 ∨ 8 < (length layout s).toNat then scratch s
  else (ethlibResult layout s).getD 0

def ethlibStatus (layout : Placement) (s : Machine) : Address :=
  if (ethlibResult layout s).isSome then 1 else 0

def requirements : Requirements where
  image := Image.riscv64Bytes.map UInt8.ofBitVec
  reference :=
    ∀ layout s base t ts, Entry layout s base → Completed layout base s t ts →
      t.regs.get? .x10 = some (ethlibValue layout s) ∧ t.regs.get? .x11 = some (ethlibStatus layout s)
  abi :=
    ∀ layout s base t ts, Entry layout s base → Completed layout base s t ts →
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
        t.regs.get? .x1 = s.regs.get? .x1 ∧ Kept s t
  memorySafety :=
    ∀ layout s base t ts, Entry layout s base → Completed layout base s t ts →
      (∀ ev ∈ ts, Granted layout base s ev) ∧ t.mem = s.mem
  termination :=
    ∀ layout s base, Entry layout s base → ∃ t ts, Completed layout base s t ts ∧ ts.length ≤ 68 ∧
      ∀ other observations, Completed layout base s other observations → other = t ∧ observations = ts
  concurrency :=
    (∀ layout s base t ts writes, Entry layout s base → Completed layout base s t ts →
      PeerWrites layout base s writes → ∀ ev ∈ ts,
        (∀ g ∈ ev.granules, ∀ j < g.2, ∀ w ∈ writes, layout.physical (g.1 + BitVec.ofNat 64 j) ≠ w.1) ∧
        (∀ a width, ev.read = some (a, width) → ∀ j < width, ∀ w ∈ writes,
          layout.physical (a + BitVec.ofNat 64 j) ≠ w.1)) ∧
    (∀ layout s base t ts writes, Entry layout s base → Completed layout base s t ts →
      (applyPhysicalWrites t writes).mem = (applyPhysicalWrites s writes).mem)
  publicTrace :=
    ∀ layout base a b af bf ta tb, Entry layout a base → Entry layout b base → SamePublic layout a b →
      Completed layout base a af ta → Completed layout base b bf tb → ta = tb
  disclosure :=
    ∀ layout base a b af bf ta tb, Entry layout a base → Entry layout b base → SamePublic layout a b →
      Completed layout base a af ta → Completed layout base b bf tb →
        ta = tb ∧ af.regs.get? .PC = bf.regs.get? .PC ∧ af.regs.get? .x10 = bf.regs.get? .x10 ∧
        af.regs.get? .x11 = bf.regs.get? .x11
  timing :=
    ∀ cost layout base a b af bf ta tb, Entry layout a base → Entry layout b base → SamePublic layout a b →
      Completed layout base a af ta → Completed layout base b bf tb → traceCost cost ta = traceCost cost tb
  effects :=
    (∀ site ∈ sites, LeafInstruction site.scalar) ∧
    (∀ base s t ts, Retires base s ts t → Kept s t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.ItemUInt.RISCV64
