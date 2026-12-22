import Proofs.Discv5NodesRecordRISCV64Stage
import Proofs.Discv5NodesRecordRISCV64Return
import Proofs.Discv5NodesRecordRISCV64Arrive
import Proofs.Discv5NodeAddRISCV64CopyBoundary

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Copy.RISCV64 (LinuxBoundary CodeLoaded codeRegion)
open Discv5.NodeAdd.RISCV64 (copyPlacement copy_child_kept Kept)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)

def stageReturn : Field → SiteIndex
  | .identifier => 105
  | .key => 111

structure StageLoad (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  image : CodeLoaded (copyPlacement p) (childPC base .copy) s
  outer : ∀ a, (copyCode base).Contains a → OuterByte l p (p.physical a)
  valid : (copyCode base).Valid
  workSep : (copyCode base).Disjoint l.workspace
  stackSep : ∀ a b, (copyCode base).Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  returnSep : ∀ f, ¬(copyCode base).Contains (sitePC base (stageReturn f))
  returnExec : ∀ f, p.executable (sitePC base (stageReturn f))
  alignment : (childPC base .copy).toNat % 4 = 0
  profile : ∀ t, Kept s t → (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Live p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (copyCode base) a width →
    a.toNat % width = 0 →
    ReadAt (view p t) t a (p.physical a) width (.InstructionFetch ())
  inputRAM : ∀ t, Live p s t → ∀ a, l.output.Contains a → ReadAt (view p t) t a (p.physical a) 1 (.Load .Data)
  storeRAM : ∀ t, Live p s t → ∀ a, l.view.Contains a → OrdinaryByteWrite t a (p.physical a)
  readAddress : ∀ t, Live p s t → ∀ addr, l.output.Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  readGrant : ∀ a, l.output.Contains a → p.readable a
  execGrant : ∀ a, (copyCode base).Contains a → p.executable a
  writeGrant : ∀ a, l.view.Contains a → p.writable a
  codeOrdinary : ∀ a, (copyCode base).Contains a → p.ordinary (p.physical a)
  inputOrdinary : ∀ a, l.output.Contains a → p.ordinary (p.physical a)
  outputOrdinary : ∀ a, l.view.Contains a → p.ordinary (p.physical a)
  disjoint : ∀ a b, (copyCode base).Contains a → l.view.Contains b → p.physical a ≠ p.physical b
  buffersDisjoint : ∀ a b, l.output.Contains a → l.view.Contains b → p.physical a ≠ p.physical b
  distinct : ∀ a b, l.view.Contains a → l.view.Contains b → p.physical a = p.physical b → a = b

variable {l : Layout} {s t : Machine} {p : Placement} {base : Address}

theorem StageLoad.ram (live : Live p s t) (h : HeaderEntry l p s base)
    (loan : StageLoad l p s base) : LinuxBoundary (copyPlacement p) t (copyCode base) l.output l.view := by
  have stable (u : Machine) (k : Copy.RISCV64.Kept t u) (f : RAMFrame p.ordinary t u) : Live p s u :=
    ⟨live.1.trans (copy_child_kept k),live.2.trans f⟩
  exact ⟨(live.1.registers _ rfl).trans h.user,fun u k => loan.profile u (live.1.trans (copy_child_kept k)),
    fun u k f => loan.fetchRAM u (stable u k f),fun u k f => loan.inputRAM u (stable u k f),
    fun u k f a found => loan.readAddress u (stable u k f) a found,
    fun u k f => h.dataProfile u (stable u k f),loan.readGrant,fun u k f => loan.storeRAM u (stable u k f),
    loan.execGrant,loan.writeGrant,loan.codeOrdinary,loan.inputOrdinary,loan.outputOrdinary,
    loan.disjoint,loan.buffersDisjoint,loan.distinct⟩

theorem stage_access {f : Field} (v : l.Valid) (h : HeaderEntry l p s base)
    (loan : StageLoad l p s base) (keep : Retained l p base s t) (live : Live p s t)
    (pc : t.regs.get? .PC = some (childPC base .copy))
    (dst : t.regs.get? .x10 = some (f.dest l).base) (src : t.regs.get? .x11 = some (f.source l).base)
    (len : t.regs.get? .x12 = some (BitVec.ofNat 64 f.width)) (sp : t.regs.get? .x2 = some l.childSP)
    (ret : t.regs.get? .x1 = some (sitePC base (stageReturn f))) :
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) t := by
  have image : CodeLoaded (copyPlacement p) (childPC base .copy) t := by
    intro i
    let a := childPC base .copy + BitVec.ofNat 64 i.val
    have inside : (copyCode base).Contains a := offset_in_region loan.valid (i := i.val) i.isLt
    have eq := (keep.cells _ (loan.outer _ inside)).trans
      ((setup h.save).2.outside _ (fun ⟨b,hit,alias⟩ => loan.stackSep a b inside hit alias))
    exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) eq).trans (loan.image i)
  have even := site_even (ready_after_save h.save (Frame.refl p s)) (stageReturn f)
  exact stage_entry (f := f) v h.target pc dst src len sp ret image loan.valid
    loan.workSep loan.alignment (loan.returnSep f) even (loan.returnExec f) (loan.ram live h)

end Discv5.NodesRecord.RISCV64
