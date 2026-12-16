import Proofs.Discv5NodesRecordList
import Proofs.Discv5NodesRecordRISCV64Total

import Proofs.Discv5OnAddNodeRISCV64Registers

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode.RISCV64 (Present Extends)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState advanceData OwnsPhysical)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 45000
set_option maxHeartbeats 4800000

open Discv5.NodeAdd.RISCV64 (Kept)

variable {l : Layout} {p : Placement} {s t : Machine} {base : Address}

def inspectTrace (l : Layout) (s : Machine) (base n : Address) : List Access :=
  prefixTrace l s base ++ (lengthTrace base l.item.base ++
    ((if 55 < n.toNat then longTrace base n else []) ++ totalTrace base))

theorem HeaderEntry.read_length (v : l.Valid) (h : HeaderEntry l p s base) (live : Live p s t) :
    WordRead p t (l.item.base+16#64) := by
  obtain ⟨addr,span⟩ := Layout.item_word v (offset := 16) (by decide)
  have first : l.item.Contains (l.item.base+16#64) := by simpa using span 0 (by decide)
  have aligned : (l.item.base+16#64).toNat % 8 = 0 := by
    change (l.item.base+BitVec.ofNat 64 16).toNat % 8 = 0
    rw [addr]
    have := Layout.item_aligned v
    omega
  exact ⟨(live.1.registers .cur_privilege rfl).trans h.user,h.dataProfile t live,
    h.readAddress t live _ (.inr first),(h.readRam t live _ (.inr span) aligned).ordinary,aligned⟩

theorem HeaderEntry.length_after (v : l.Valid) (h : HeaderEntry l p s base)
    (n : Address) (length : mappedBytes (view p s) (l.item.base+16#64) 8 = n)
    (mem : t.mem = (pushState p s base 13).mem) :
    mappedBytes (view p t) (l.item.base+16#64) 8 = n := by
  apply Eq.trans _ length
  have frame := (setup h.save).2
  apply mappedBytes_congr_at
  intro i hi
  have same := frame.outside (p.physical (l.item.base+16#64+BitVec.ofNat 64 i))
    (fun ⟨b,hb,eq⟩ => h.itemApart _ b ((Layout.item_word v (offset := 16) (by decide)).2 i hi) hb eq)
  simp only [view,mem]
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

def PreservesFixed (s t : Machine) :=
  ∀ r, Copy.RISCV64.WritableRegister r = false → Present s r → Present t r

theorem checked_domain (l : Layout) (p : Placement) (s : Machine) (base : Address) :
    Extends s (checked l p s base) := by
  unfold checked guarded guardCompare guardMoves branchState
  exact ((((((((Extends.push p s base 13).advance _ .x26 _).advance _ .x9 _).advance _ .x18 _).advance
    _ .x19 _).advance _ .x5 _).advance _ .x17 _).putReg .nextPC _).putReg .PC _

theorem measured_domain {u b : Machine} {n k : Address}
    (prior : Extends s u) (loop : Counted (tested u base n) b base k) :
    PreservesFixed s (measured b base (total n)) := by
  have test : Extends s (tested u base n) := by
    unfold tested initialized branchState
    exact ((((prior.advance _ .x7 _).advance _ .x21 _).advance _ .x17 _).putReg .nextPC _).putReg .PC _
  have last : Extends b (measured b base (total n)) := by
    unfold measured branchState
    exact ((((Extends.refl b).advance _ .x22 _).advance _ .x17 _).putReg .nextPC _).putReg .PC _
  intro r fixed found
  apply last r
  by_cases eq : r = .x21
  · subst r
    exact ⟨_,loop.counter⟩
  have pc : r ≠ .PC := by intro h; subst r; contradiction
  have np : r ≠ .nextPC := by intro h; subst r; contradiction
  have tmp : r ≠ .x5 := by intro h; subst r; contradiction
  unfold Present
  rw [loop.rest r pc np tmp eq]
  exact test r found

structure Measured (l : Layout) (p : Placement) (s t : Machine) (base n : Address) : Prop where
  domain : PreservesFixed s t
  live : Live p s t
  loaded : ImageMapped (view p t) base linkedBytes
  pc : t.regs.get? .PC = some (sitePC base (totalTarget (total n)))
  mem : t.mem = (pushState p s base 13).mem
  sp : t.regs.get? .x2 = some (stack s).base
  work : t.regs.get? .x26 = some l.workspace.base
  item : t.regs.get? .x9 = some l.item.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  width : t.regs.get? .x21 = some (BitVec.ofNat 64 (prefixWidth n))
  size : t.regs.get? .x22 = some (total n)
  arg : t.regs.get? .x10 = s.regs.get? .x10
  shape : ∃ b, Counted (tested (checked l p s base) base n) b base (BitVec.ofNat 64 (prefixWidth n)) ∧
    t = measured b base (total n)

theorem inspected_regs (l : Layout) (p : Placement) (s : Machine) (base n : Address) :
    let u := checked l p s base
    let a := tested u base n
    u.regs.get? .x9 = some l.item.base ∧ a.regs.get? .x7 = some n ∧ a.regs.get? .x21 = some 1#64 ∧
    a.regs.get? .x2 = u.regs.get? .x2 ∧ a.regs.get? .x10 = u.regs.get? .x10 ∧
    a.regs.get? .x26 = some l.workspace.base ∧ a.regs.get? .x9 = some l.item.base ∧
    a.regs.get? .x18 = some l.request.base ∧ a.regs.get? .x19 = some l.lookup := by
  intro u a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [a,u,tested,initialized,checked,guarded,guardMoves,guardCompare,branchState,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [read_put]

theorem after_measure (b : Machine) (base size : Address) :
    let t := measured b base size
    t.regs.get? .x22 = some size ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x22 → r ≠ .x17 →
      t.regs.get? r = b.regs.get? r := by
  intro t
  constructor
  · unfold t measured branchState advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  · intro r h1 h2 h3 h4
    unfold t measured branchState advanceData
    simp only [read_put_other _ _ _ _ h1,read_put_other _ _ _ _ h2,
      read_put_other _ _ _ _ h3,read_put_other _ _ _ _ h4]

set_option maxHeartbeats 1200000 in
theorem inspect_from {u : Machine} (v : l.Valid) (h : HeaderEntry l p s base) (d : Descriptor l)
    (length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length)
    (origin : u = checked l p s base)
    (domain : Extends s u) (live : Live p s u) (pc : u.regs.get? .PC = some (sitePC base 21))
    (sp : u.regs.get? .x2 = some (stack s).base) (arg : u.regs.get? .x10 = s.regs.get? .x10)
    (mem : u.mem = (pushState p s base 13).mem) (loaded : ImageMapped (view p u) base linkedBytes)
    (item : u.regs.get? .x9 = some l.item.base)
    (src : (tested u base d.length).regs.get? .x7 = some d.length)
    (ctr : (tested u base d.length).regs.get? .x21 = some 1#64)
    (sp' : (tested u base d.length).regs.get? .x2 = u.regs.get? .x2)
    (arg' : (tested u base d.length).regs.get? .x10 = u.regs.get? .x10)
    (work : (tested u base d.length).regs.get? .x26 = some l.workspace.base)
    (atItem : (tested u base d.length).regs.get? .x9 = some l.item.base)
    (req : (tested u base d.length).regs.get? .x18 = some l.request.base)
    (look : (tested u base d.length).regs.get? .x19 = some l.lookup) :
    ∃ t, BodyReplay base (link s) u (lengthTrace base l.item.base ++
      ((if 55 < d.length.toNat then longTrace base d.length else []) ++ totalTrace base)) t ∧
      Measured l p s t base d.length := by
  let a := tested u base d.length
  have ready (t : Machine) (k : Kept u t) (m : t.mem = u.mem) : Ready p t base (link s) :=
    h.ready (after_local live k m) (image_same loaded m)
  obtain ⟨body,kept,cut⟩ := length_run (n := d.length) (item := l.item.base) ready
    (fun _ k m => h.read_length v (after_local live k m)) pc item (h.length_after v d.length length mem)
  have ac (t : Machine) (k : Kept a t) (m : t.mem = a.mem) : Ready p t base (link s) :=
    ready t (kept.trans k) m
  have widths : ∃ b, BodyReplay base (link s) a
      (if 55 < d.length.toNat then longTrace base d.length else []) b ∧
      Counted a b base (BitVec.ofNat 64 (prefixWidth d.length)) := by
    by_cases long : 55 < d.length.toNat
    · rw [if_pos long]
      rw [lengthTarget,if_pos long] at cut
      obtain ⟨b,path,done,_⟩ := expand_run (n := d.length) ac cut src ctr long
      exact ⟨b,path,done⟩
    · rw [if_neg long,prefixWidth,if_pos (by omega)]
      rw [lengthTarget,if_neg long] at cut
      exact ⟨a,.done a,.refl a,rfl,cut,ctr,fun _ _ _ _ _ => rfl⟩
  obtain ⟨b,mid,done⟩ := widths
  have bc (t : Machine) (k : Kept b t) (m : t.mem = b.mem) : Ready p t base (link s) :=
    ac t (done.live.trans k) (m.trans done.mem)
  have payload := (done.rest .x7 (by decide) (by decide) (by decide) (by decide)).trans src
  obtain ⟨tail,final,atPc⟩ := total_run bc done.pc payload done.counter
  have unchanged : (measured b base (total d.length)).mem = u.mem := done.mem
  obtain ⟨size,rest⟩ := after_measure b base (total d.length)
  refine ⟨measured b base (total d.length),body.append (mid.append tail),measured_domain domain done,after_local live
    (kept.trans (done.live.trans final)) unchanged,image_same loaded unchanged,atPc,unchanged.trans mem,
    ?_,?_,?_,?_,?_,?_,size,?_,?_⟩
  · exact (rest .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((done.rest .x2 (by decide) (by decide) (by decide) (by decide)).trans (sp'.trans sp))
  · exact (rest .x26 (by decide) (by decide) (by decide) (by decide)).trans
      ((done.rest .x26 (by decide) (by decide) (by decide) (by decide)).trans work)
  · exact (rest .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((done.rest .x9 (by decide) (by decide) (by decide) (by decide)).trans atItem)
  · exact (rest .x18 (by decide) (by decide) (by decide) (by decide)).trans
      ((done.rest .x18 (by decide) (by decide) (by decide) (by decide)).trans req)
  · exact (rest .x19 (by decide) (by decide) (by decide) (by decide)).trans
      ((done.rest .x19 (by decide) (by decide) (by decide) (by decide)).trans look)
  · exact (rest .x21 (by decide) (by decide) (by decide) (by decide)).trans done.counter
  · exact (rest .x10 (by decide) (by decide) (by decide) (by decide)).trans
      ((done.rest .x10 (by decide) (by decide) (by decide) (by decide)).trans (arg'.trans arg))
  · exact ⟨b, by rw [← origin]; exact done, rfl⟩

theorem inspect (v : l.Valid) (h : HeaderEntry l p s base) (d : Descriptor l)
    (length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length) :
    ∃ t, BodyReplay base (link s) s (inspectTrace l s base d.length) t ∧ Measured l p s t base d.length := by
  obtain ⟨head,live,pc,sp,arg,mem,loaded⟩ := after_guard v h
  rw [d.list_tag] at pc
  obtain ⟨item,src,ctr,sp',arg',work,atItem,req,look⟩ := inspected_regs l p s base d.length
  obtain ⟨t,path,done⟩ := inspect_from v h d length rfl (checked_domain l p s base) live pc sp arg mem loaded item src ctr sp' arg'
    work atItem req look
  exact ⟨t,head.append path,done⟩

end Discv5.NodesRecord.RISCV64
