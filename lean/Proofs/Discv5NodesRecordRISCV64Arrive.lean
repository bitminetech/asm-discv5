import Proofs.Discv5NodesRecordRISCV64Handoff
import Proofs.Discv5NodesRecordRISCV64Copy

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState advanceData OwnsPhysical OrdinaryWordWrite)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 36000
set_option maxHeartbeats 2900000

structure CopySite {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s t : Machine) : Prop where
  domain : PreservesFixed s t
  pc : t.regs.get? .PC = some (childPC base .copy)
  ret : t.regs.get? .x1 = some (sitePC base 49)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  dst : t.regs.get? .x10 = some d.recordData.base
  src : t.regs.get? .x11 = some d.inputSpan.base
  len : t.regs.get? .x12 = some d.lengthWord
  work : t.regs.get? .x26 = some l.workspace.base
  record : t.regs.get? .x20 = some l.record.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  header : Header l (view p t).byteAt d.lengthWord
  event : WireBytes d (view p t).byteAt
  frame : ∀ physical : Address, (∀ a, l.record.Contains a → physical ≠ p.physical a) →
    t.mem[physical.toNat]? = (pushState p s base 13).mem[physical.toNat]?
  preparation : ∃ u, Measured l p s u base d.length ∧
    t = handoff (headerState l d.lengthWord p base u) base l.workspace.base l.record.base (BitVec.ofNat 64 d.payload)
    (BitVec.ofNat 64 (prefixWidth d.length)) d.lengthWord

variable {l : Layout} {d : Descriptor l} {p : Placement} {s : Machine} {base : Address}

def arriveTrace (d : Descriptor l) (s : Machine) (base : Address) :=
  inspectTrace l s base d.length ++ (headerTrace l base ++ handoffTrace base l.item.base)

theorem HeaderEntry.read_offset {t : Machine} (v : l.Valid) (h : HeaderEntry l p s base) (live : Live p s t) :
    WordRead p t (l.item.base+8#64) := by
  obtain ⟨addr,span⟩ := Layout.item_word v (offset := 8) (by decide)
  have first : l.item.Contains (l.item.base+8#64) := by simpa using span 0 (by decide)
  have aligned : (l.item.base+8#64).toNat % 8 = 0 := by
    change (l.item.base+BitVec.ofNat 64 8).toNat % 8 = 0
    rw [addr]
    have := Layout.item_aligned v
    omega
  exact ⟨(live.1.registers .cur_privilege rfl).trans h.user,h.dataProfile t live,
    h.readAddress t live _ (.inr first),(h.readRam t live _ (.inr span) aligned).ordinary,aligned⟩

theorem handoff_regs (s : Machine) (base work record offset width size : Address) :
    let u := handoff s base work record offset width size
    u.regs.get? .PC = some (childPC base .copy) ∧ u.regs.get? .x1 = some (sitePC base 49) ∧
    u.regs.get? .x2 = s.regs.get? .x2 ∧ u.regs.get? .x10 = some (record+24#64) ∧
    u.regs.get? .x11 = some (offset+9408#64+work-width) ∧ u.regs.get? .x12 = some size ∧
    u.regs.get? .x26 = s.regs.get? .x26 ∧ u.regs.get? .x20 = s.regs.get? .x20 ∧
    u.regs.get? .x18 = s.regs.get? .x18 ∧ u.regs.get? .x19 = s.regs.get? .x19 := by
  intro u
  refine ⟨read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    unfold u handoff called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals exact advance_value _ _ _ _ (by decide)

theorem header_regs (l : Layout) (size : Address) (p : Placement) (base : Address) (s : Machine) :
    let u := headerState l size p base s
    u.regs.get? .x18 = s.regs.get? .x18 ∧ u.regs.get? .x19 = s.regs.get? .x19 := by
  intro u
  constructor <;> unfold u headerState
  all_goals
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem arrived (v : l.Valid) (h : HeaderEntry l p s base) (small : d.wire.size ≤ 300)
    (event : WireBytes d (view p s).byteAt)
    (length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length)
    (offset : mappedBytes (view p s) (l.item.base+8#64) 8 = BitVec.ofNat 64 d.payload)
    (itemApart : ∀ a b, l.item.Contains a → l.record.Contains b → p.physical a ≠ p.physical b)
    (stackApart : ∀ a b, l.message.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (normal : ∀ a, l.record.Contains a → p.ordinary (p.physical a))
    (contiguous : ∀ off, off+8 ≤ 24 → off%8 = 0 → Contiguous p (slot l off))
    (distinct : ∀ a b, l.record.Contains a → l.record.Contains b → p.physical a = p.physical b → a = b)
    (codeApart : ∀ a b, (callerCode base).Contains a → l.record.Contains b → p.physical a ≠ p.physical b)
    (eventApart : ∀ a b, l.message.Contains a → l.record.Contains b → p.physical a ≠ p.physical b)
    (write : ∀ t, Live p s t → ∀ off, off+8 ≤ 24 → off%8 = 0 →
      OrdinaryWordWrite t (slot l off) (p.physical (slot l off))) :
    ∃ t, BodyReplay base (link s) s (arriveTrace d s base) t ∧ CopySite d p base s t := by
  obtain ⟨u,path,done⟩ := inspect v h d length
  have pc := done.pc
  rw [totalTarget,d.total_word v,Descriptor.lengthWord,d.source_count v,if_neg (Nat.not_lt.mpr small)] at pc
  have trans {t} (more : Live p u t) : Live p s t :=
    ⟨done.live.1.trans more.1,done.live.2.trans more.2⟩
  have region (t : Machine) (k : Staged l p u t) : Ready p t base (link s) := by
    apply h.ready (trans k.live)
    intro i hi
    have own : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
      apply offset_in_region h.save.callerValid
      change i < 442 at hi
      change i < 444
      omega
    have eq := k.outside (p.physical _) (fun a inside => codeApart _ a own inside)
    exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) eq).trans (done.loaded i hi)
  have access : HeaderAccess l p u base (link s) :=
    ⟨v,normal,contiguous,distinct,region,fun t k => write t (trans k)⟩
  have len := done.size.trans (congrArg some (d.total_word v))
  obtain ⟨m,eq,stores,km,header,start,record,workspace,size,arg,pre,sp⟩ :=
    header_effect access pc done.work len
  have read := h.read_offset v (trans (km.putReg .nextPC (fallPC base 40) rfl).live)
  have data : mappedBytes (view p m) (l.item.base+8#64) 8 = BitVec.ofNat 64 d.payload := by
    apply Eq.trans _ offset
    apply mappedBytes_congr_at
    intro i hi
    let a := l.item.base+8#64+BitVec.ofNat 64 i
    have hit : l.item.Contains a := (Layout.item_word v (offset := 8) (by decide)).2 i hi
    have same := km.outside (p.physical a) (fun b hb => itemApart a b hit hb)
    rw [done.mem] at same
    have frame := (setup h.save).2.outside (p.physical a)
      (fun ⟨b,hb,alias⟩ => h.itemApart a b hit hb alias)
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) (same.trans frame)
  let t := handoff m base l.workspace.base l.record.base (BitVec.ofNat 64 d.payload)
    (BitVec.ofNat 64 (prefixWidth d.length)) d.lengthWord
  obtain ⟨run,kt⟩ := handoff_run access km start (arg.trans done.item) workspace record size
    (pre.trans done.width) read data aligned
  obtain ⟨dest,ret,stackEq,dst,input,n,work,recBase,request,lookup⟩ :=
    handoff_regs m base l.workspace.base l.record.base (BitVec.ofNat 64 d.payload)
      (BitVec.ofNat 64 (prefixWidth d.length)) d.lengthWord
  obtain ⟨req,look⟩ := header_regs l d.lengthWord p base u
  rw [← eq] at req look
  have frame (addr : Address) (out : ∀ a, l.record.Contains a → addr ≠ p.physical a) :
      t.mem[addr.toNat]? = (pushState p s base 13).mem[addr.toNat]? := by
    rw [← done.mem]
    exact kt.outside addr out
  refine ⟨t,path.append (stores.append run),
    fun r fixed found => kt.domain r (done.domain r fixed found),dest,ret,trans kt.live,?_,dst,
    input.trans (congrArg some (d.source_addr v)),n,work.trans workspace,recBase.trans record,
    request.trans (req.trans done.request),lookup.trans (look.trans done.lookup),header,?_,frame,⟨u,done,by rw [← eq]⟩⟩
  · apply stackEq.trans
    apply sp.trans
    apply done.sp.trans
    apply congrArg some
    change stackPointer s - 112#64 = _
    rw [h.sp,Layout.childSP,h.target]; rfl
  · apply event.preserve v
    intro a inside
    have noStack : ¬OwnsPhysical p s (p.physical a) :=
      fun ⟨b,hit,alias⟩ => stackApart a b inside hit alias
    have same := (frame (p.physical a) (fun b hit => eventApart a b inside hit)).trans
      ((setup h.save).2.outside _ noStack)
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

end Discv5.NodesRecord.RISCV64
