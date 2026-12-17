import ImportedProofs.Discv5OnNodes.RISCV64Post
import ImportedProofs.Discv5OnNodes.RISCV64PassB

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.Bucket.RISCV64 (pushState)
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)
open Discv5.OnAddNode (Target)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure VisitText (p : Placement) (s : Machine) (base : Address) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link s)
  callerLoaded : ImageMapped (view p s) base linkedBytes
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

structure VisitAccess (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  text : VisitText p s base
  distinct : DistinctSlots p s
  itemApart : ∀ a b, l.item.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Live p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Live p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  readAddress : ∀ t, Live p s t → ∀ addr, (stack s).Contains addr ∨ l.item.Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Live p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  readRam : ∀ t, Live p s t → ∀ a, Span (stack s) a 8 ∨ Span l.item a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)

structure VisitLoad {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine) (linked : LinkedImage) where
  itemApart : ∀ a b, l.item.Contains a → l.record.Contains b → p.physical a ≠ p.physical b
  stackApart : ∀ a b, l.message.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off)
  write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
    OrdinaryWordWrite t (slot l off) (p.physical (slot l off))
  copy : CopyLoad l p s base
  scratch : ScratchLoan l p s base
  decoder : DecodeLoad l p base s linked
  returnSite : ReturnLoad l p base s
  filter : AdmitLoad l p base s
  writes : WriteLoad d p base s

structure VisitHost (l : Layout) (p : Placement) (s : Machine) (base : Address) (linked : LinkedImage) (parsed : OnNodes.Parsed l) where
  access : VisitAccess l p s base
  load : ∀ d : Descriptor l, parsed.item = some d → d.wire.size ≤ 300 → VisitLoad d p base s linked

end Discv5.NodesRecord.RISCV64
