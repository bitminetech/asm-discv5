import Models.Discv5HandleMessageRISCV64
import Proofs.Discv5BucketRISCV64Fetch
import Proofs.RISCV64LinkedFetch

noncomputable section

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

inductive Binary where
  | runner | node
  deriving DecidableEq

def decoderSite : Binary → Site
  | .runner => ⟨128, .base 0x731060ef, .JAL (28464, .Regidx 1), .JAL (28464, .Regidx 1)⟩
  | .node => ⟨128, .base 0x3d0070ef, .JAL (29648, .Regidx 1), .JAL (29648, .Regidx 1)⟩

def imageBytes (b : Binary) : List (BitVec 8) :=
  let call := match b with
    | .runner => [0xef,0x60,0x10,0x73]
    | .node => [0xef,0x70,0x00,0x3d]
  linkedBytes.take 128 ++ call ++ linkedBytes.drop 132

def Present (p : Placement) (s : Machine) (base : Address) :=
  ∃ b, ImageMapped (view p s) base (imageBytes b)

def Listed (site : Site) :=
  (site ∈ sites ∧ site.offset ≠ 128) ∨ ∃ b, site = decoderSite b

/-- The final compressed return uses the first half of the last four-byte fetch granule. -/
def callerCode (base : Address) : Region := ⟨base,316⟩

structure Ready (p : Placement) (s : Machine) (base stop : Address) : Prop where
  valid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains stop
  loaded : Present p s base
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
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
  callerLoaded : Present p s base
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
  | .Regidx 11 => (s.regs.get? .x11).getD 0
  | .Regidx 19 => (s.regs.get? .x19).getD 0
  | .Regidx 9 => (s.regs.get? .x9).getD 0
  | .Regidx 18 => (s.regs.get? .x18).getD 0
  | .Regidx 21 => (s.regs.get? .x21).getD 0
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
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : Listed site)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : BodyReplay base stop t tail u) :
    BodyReplay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

end Discv5.HandleMessage.RISCV64
