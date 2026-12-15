import Proofs.Discv5OnAddNodeRISCV64Handoff
import Proofs.Discv5OnAddNodeRISCV64Copy
import Proofs.Discv5OnAddNodeTransfer

namespace Discv5.OnAddNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState advanceData OwnsPhysical OrdinaryWordWrite)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure CopySite (l : Layout) (p : Placement) (base : Address) (s t : Machine) : Prop where
  domain : Extends s t
  pc : t.regs.get? .PC = some (childPC base .copy)
  ret : t.regs.get? .x1 = some (sitePC base 31)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  dst : t.regs.get? .x10 = some l.recordData.base
  src : t.regs.get? .x11 = some l.payload.base
  len : t.regs.get? .x12 = some l.lengthWord
  work : t.regs.get? .x26 = some l.workspace.base
  record : t.regs.get? .x19 = some l.record.base
  header : Header l (view p t).byteAt
  event : EventBytes l (view p t).byteAt
  frame : ∀ physical : Address, (∀ a, l.record.Contains a → physical ≠ p.physical a) →
    t.mem[physical.toNat]? = (pushState p s base 13).mem[physical.toNat]?

variable {l : Layout} {p : Placement} {s : Machine} {base : Address}

theorem guard_values (l : Layout) (p : Placement) (s : Machine) (base : Address) :
    let t := checked l p s base
    t.regs.get? .x26 = some l.workspace.base ∧ t.regs.get? .x9 = some l.event.base ∧
      t.regs.get? .x18 = some l.lengthWord := by
  intro t
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold t checked guarded branchState guardCompare guardMoves
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)

theorem arrived (v : l.Valid) (h : HeaderEntry l p s base) (small : l.wire.size ≤ 300)
    (event : EventBytes l (view p s).byteAt)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (normal : ∀ a, l.record.Contains a → p.ordinary (p.physical a))
    (contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off))
    (distinct : ∀ a b, l.record.Contains a → l.record.Contains b → p.physical a = p.physical b → a = b)
    (codeApart : ∀ a b, (callerCode base).Contains a → l.record.Contains b → p.physical a ≠ p.physical b)
    (eventApart : ∀ a b, l.event.Contains a → l.record.Contains b → p.physical a ≠ p.physical b)
    (write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
      OrdinaryWordWrite t (slot l off) (p.physical (slot l off))) :
    ∃ t, t = handoff l p base (checked l p s base) ∧ BodyReplay base (link s) s (prefixTrace l s base ++ prepareTrace l base) t ∧
      CopySite l p base s t := by
  let u := checked l p s base
  obtain ⟨path,live,pc,sp,_,mem,loaded⟩ := after_guard v h
  rw [guardTarget,if_neg (Layout.admitted v small)] at pc
  have trans {t} (more : Live p u t) : Live p s t :=
    ⟨live.1.trans more.1,live.2.trans more.2⟩
  have region (t : Machine) (k : Staged l p u t) : Ready p t base (link s) := by
    apply h.ready (trans k.live)
    intro i hi
    have own : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
      apply offset_in_region h.save.callerValid
      change i < 170 at hi
      change i < 172
      omega
    have eq := k.outside (p.physical _) (fun a inside => codeApart _ a own inside)
    exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) eq).trans (loaded i hi)
  have access : HeaderAccess l p u base (link s) :=
    ⟨v,normal,contiguous,distinct,region,fun t k => write t (trans k)⟩
  obtain ⟨work,src,len⟩ := guard_values l p s base
  obtain ⟨t,eq,run,kt,header,dest,ret,stackEq,dst,input,n,record,workspace⟩ :=
    prepare_run access pc work len src aligned
  have frame (addr : Address) (out : ∀ a, l.record.Contains a → addr ≠ p.physical a) :
      t.mem[addr.toNat]? = (pushState p s base 13).mem[addr.toNat]? := by
    rw [kt.outside addr out]
    change (checked l p s base).mem[addr.toNat]? = _
    rw [mem]
  refine ⟨t,eq,path.append run,(Extends.check l p s base).trans kt.domain,dest,ret,trans kt.live,?_,dst,input,n,workspace,record,header,?_,frame⟩
  · apply stackEq.trans
    apply sp.trans
    apply congrArg some
    change stackPointer s - 112#64 = _
    rw [h.sp,Layout.childSP,h.target]; rfl
  · apply event.preserve v
    intro a inside
    have noStack : ¬OwnsPhysical p s (p.physical a) :=
      fun ⟨b,hit,eq⟩ => h.eventApart a b inside hit eq
    have eq := (frame (p.physical a) (fun b hit => eventApart a b inside hit)).trans
      ((setup h.save).2.outside _ noStack)
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) eq

end Discv5.OnAddNode.RISCV64
