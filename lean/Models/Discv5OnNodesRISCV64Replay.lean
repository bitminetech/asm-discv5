import Models.Discv5OnNodesRISCV64
import Proofs.Discv5BucketRISCV64Fetch
import Proofs.RISCV64LinkedFetch

noncomputable section

namespace Discv5.OnNodes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

/-- The final compressed return uses the first half of the last four-byte fetch granule. -/
def callerCode (base : Address) : Region := ⟨base,316⟩

structure Ready (p : Placement) (s : Machine) (base stop : Address) : Prop where
  valid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains stop
  loaded : ImageMapped (view p s) base linkedBytes
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  integerM : (currentlyEnabled .Ext_M).run s = .ok true s
  optionalM : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run s = .ok enabled s
  landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p s) s a width (.InstructionFetch ())

structure SaveEntry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackLower : 112 ≤ (stackPointer s).toNat
  stackAligned : (stackPointer s).toNat % 16 = 0
  saved : ∀ i < 13, ∃ v, savedGpr s i = some v
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link s)
  callerLoaded : ImageMapped (view p s) base linkedBytes
  integerM : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t
  optionalM : ∀ t, Stable p s t → ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p s t → ∀ addr, Span (stack s) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack s).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack s) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack s).Contains b → p.physical a ≠ p.physical b

def dataRegister (s : Machine) : regidx → Address
  | .Regidx 2 => stackPointer s
  | .Regidx 5 => (s.regs.get? .x5).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 20 => (s.regs.get? .x20).getD 0
  | .Regidx 22 => (s.regs.get? .x22).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .LOAD (imm, address, _, _, _) | .STORE (imm, _, address, _) =>
    dataRegister s address + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

inductive BodyReplay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : BodyReplay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : BodyReplay base stop t tail u) :
    BodyReplay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

end Discv5.OnNodes.RISCV64
