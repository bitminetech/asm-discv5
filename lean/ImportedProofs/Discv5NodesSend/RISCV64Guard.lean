import ImportedProofs.Discv5NodesSend.Index
import ImportedProofs.Discv5NodesSend.RISCV64Copy

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

theorem Carried.updated (h : Carried s)
    (idx : ∃ v, t.regs.get? .x9 = some v) (ptr : ∃ v, t.regs.get? .x21 = some v)
    (keep : ∀ u, DataReg u → u ≠ .x9 → u ≠ .x21 → t.regs.get? u = s.regs.get? u) : Carried t := by
  intro j hj nz
  by_cases two : j = 2
  · subst j; exact idx
  by_cases six : j = 6
  · subst j; exact ptr
  obtain ⟨v,hv⟩ := h j hj nz
  refine ⟨v,Eq.trans ?_ hv⟩
  have split : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact keep .x8 (by unfold DataReg; decide) (by decide) (by decide)
  · contradiction
  · exact keep .x18 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x19 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x20 (by unfold DataReg; decide) (by decide) (by decide)
  · contradiction
  · exact keep .x22 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x23 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x24 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x25 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x26 (by unfold DataReg; decide) (by decide) (by decide)
  · exact keep .x27 (by unfold DataReg; decide) (by decide) (by decide)

structure Held (p : Placement) (base : Address) (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Machine) (k : Nat) (a : Id) (s : Machine) : Prop where
  work : s.regs.get? .x26 = some l.scratch.base
  idx : s.regs.get? .x9 = some (index r k)
  limit : s.regs.get? .x18 = some r.hi
  ptr : s.regs.get? .x21 = some (atField l a.length)
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (ramView p (pushState p initial base 13)) (ramView p s)
  stored : Stored (ramView p s) l a
  carried : Carried s

structure Here (p : Placement) (base : Address) (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Machine) (k : Nat) (a : Id) (j : SiteIndex) (s : Machine) : Prop extends Held p base l r code initial k a s where
  pc : s.regs.get? .PC = some (sitePC base j)
  sp : s.regs.get? .x2 = some (level l)

variable {k : Nat} {a : Id} {j : SiteIndex}

namespace Here
variable (w : Here p base l r code initial k a j s) (o : Start p base l i r code initial)
include w o

theorem stable_data : Reply.Stable l (ramView p initial) (ramView p s) :=
  stable o.space o.save w.frame

theorem source : Source (ramView p s) l r := o.source.keep o.space o.save w.frame

theorem input : Reply.Before (ramView p s) l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : (ramView p s).read8 q = (ramView p initial).read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

end Here

theorem Writing.begin (w : Writing p base l r code initial 25 r.first s)
    (platform : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s [mark base 25] (beginLoop base (atField l r.first.length) s) ∧
    Here p base l r code initial 0 r.first 26 (beginLoop base (atField l r.first.length) s) := by
  have run := begin_loop (platform _ (.refl s) rfl) w.pc w.ptr
  let t := beginLoop base (atField l r.first.length) s
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .x21) (c : u ≠ .nextPC) :
      t.regs.get? u = s.regs.get? u := advance_other _ _ _ _ _ a b c
  have idx := (same .x9 (by decide) (by decide) (by decide)).trans w.lo
  have ptr : t.regs.get? .x21 = some (atField l r.first.length) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have kept : fixedRegs t = fixedRegs s := Prod.ext
    (same .x3 (by decide) (by decide) (by decide)) (same .x4 (by decide) (by decide) (by decide))
  have saved : Carried t := w.carried.updated ⟨_,idx⟩ ⟨_,ptr⟩
    (fun u hu _ ne => same u hu.1 ne hu.2.2.1)
  exact ⟨run.1,⟨(same .x26 (by decide) (by decide) (by decide)).trans w.work,idx,
    (same .x18 (by decide) (by decide) (by decide)).trans w.hi,ptr,
    kept.trans w.fixed,w.frame,w.stored,saved⟩,read_put _ _ _,
    (same .x2 (by decide) (by decide) (by decide)).trans w.sp⟩

theorem Here.select (h : Here p base l r code initial k a 26 s)
    (platform : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s (selectTrace base) (tested base (index r k) r.hi s) ∧
    Here p base l r code initial k a (loopTarget (index r k) r.hi) (tested base (index r k) r.hi s) := by
  have path := select_run platform h.pc h.idx h.limit
  let t := (tested base (index r k) r.hi s)
  have same (u : Register) (a : u ≠ .PC) (b : u ≠ .nextPC) :
      t.regs.get? u = s.regs.get? u := by
    unfold t tested branchState
    rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b]
  have kept : fixedRegs t = fixedRegs s := Prod.ext
    (same .x3 (by decide) (by decide)) (same .x4 (by decide) (by decide))
  have saved : Carried t := h.carried.transfer (fun u hu => same u hu.1 hu.2.2.1)
  exact ⟨path.1,⟨(same .x26 (by decide) (by decide)).trans h.work,
    (same .x9 (by decide) (by decide)).trans h.idx,(same .x18 (by decide) (by decide)).trans h.limit,
    (same .x21 (by decide) (by decide)).trans h.ptr,kept.trans h.fixed,h.frame,h.stored,saved⟩,
    path.2.2,(same .x2 (by decide) (by decide)).trans h.sp⟩

theorem advance_target (o : Start p base l i r code initial) (fit : k < r.records.length) :
    loopTarget (index r k) r.hi = 27 := by
  rw [loopTarget,if_neg (fun h => (Nat.ne_of_lt fit) ((o.source.complete fit.le).mp h))]

theorem exit_target (o : Start p base l i r code initial) :
    loopTarget (index r r.records.length) r.hi = 42 := by
  rw [loopTarget,if_pos ((o.source.complete (Nat.le_refl _)).mpr rfl)]

end Discv5.NodesSend.RISCV64
