import ImportedProofs.Discv5OnPong.RefreshView
import ImportedProofs.Discv5OnPong.RISCV64Comparable
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

def Context (p : Placement) (_base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (_code : Address → Prop) (initial : Machine) : OnPong.Op → Machine → Prop
  | .copyIP, _ => ipRoot l i.query ≠ 0#64
  | .request, s => Selected i ∧ Closed l i d (indexOf i) (ramView p initial) (ramView p s) ∧
      refresh i (sequenceOf i) (indexOf i) = some (peerOf i)
  | _, _ => True

theorem Entry.refined (g : Entry c) {es} (run : Execution c es t) :
    Chain (fun op s e t => Audit c op s e t ∧ Context p base l i d code initial op s) (route i d) initial es t := by
  have rules : Rules (Step c) (fun op s e t => Audit c op s e t ∧ Context p base l i d code initial op s)
      (Edge i d) (route i d) initial (Inv p base l i d code initial) := by
    intro ph op next edge s before w
    have h := g.rules _ _ _ edge _ before w
    refine ⟨h.1,?_⟩
    intro e u path
    obtain ⟨audit,after⟩ := h.2 _ _ path
    refine ⟨⟨audit,?_⟩,after⟩
    cases edge with
    | copyIP => exact w.2.2.2.2.1.live
    | request => exact ⟨w.2.1,w.2.2.1,w.2.2.2.1⟩
    | _ => trivial
  exact ((rules.complete (program_path i d) rfl).2 _ _ run).1

theorem request_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .request_start) (sitePC base 99))
    (h' : Handoff p base l code other s' u' (childPC base .request_start) (sitePC base 99))
    (o : Start p base l i d code initial) (o' : Start p base l i d' code other)
    (before : Context p base l i d code initial .request s)
    (before' : Context p base l i d' code other .request s') :
    RequestStart.RISCV64.Comparable (c.request u) (c'.request u') := by
  obtain ⟨selected,closed,update⟩ := before
  obtain ⟨_,closed',_⟩ := before'
  have keep := closed.keep h.setup.same
  have keep' := closed'.keep h'.setup.same
  refine ⟨by rw [stackPointer,stackPointer,h.sp,h'.sp],?_,?_,?_⟩
  · rw [keep.vacant o.before selected.hit,keep'.vacant o'.before selected.hit]
  · intro j _
    have seq := (keep.header o.before.valid selected.hit).1.trans
      (same.sequence.trans (keep'.header o'.before.valid selected.hit).1.symm)
    simp only [RequestStart.message,RequestStart.Args.message,sendLayout,seq,and_self]
  · intro j _
    refine ⟨?_,same.bindings u u' j⟩
    rw [keep.packet o.before.valid selected.hit,keep'.packet o'.before.valid selected.hit]
    exact same.choice selected update

theorem Comparable.ending_eq (same : Comparable c c') :
    (ending l i (after i d) (indexOf i)) = (ending l i (after i d') (indexOf i)) := by
  have cap := same.capacity
  have used := same.used
  have now := same.now
  unfold after
  rw [cap,used]
  cases e : publish i.query d'.capacity d'.used with
  | none => simp only [ending,cap,used,now]
  | some pair => cases pair; simp only [ending,now]

theorem retire_trace (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 86))
    (h' : Handoff p base l code other s' u' (childPC base .request_end) (sitePC base 86))
    {ys ys' : List RequestEnd.RISCV64.Event}
    (en : RequestEnd.RISCV64.Boundary (c.retire u))
    (en' : RequestEnd.RISCV64.Boundary (c'.retire u'))
    (run : RequestEnd.RISCV64.Execution (c.retire u) ys t)
    (run' : RequestEnd.RISCV64.Execution (c'.retire u') ys' t') :
    ys = ys' := by
  have aux (j : RequestEnd.Input) (eq : (ending l i (after i d) (indexOf i)) = j)
      (r : RequestEnd.RISCV64.Driver p (childPC base .request_end) l j (fun _ => after i d') (after i d') (borrow l code) u')
      (g : RequestEnd.RISCV64.Boundary r)
      (path : RequestEnd.RISCV64.Execution r ys' t') : ys = ys' := by
    subst j
    apply links.finish.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _ en g _ _ _ _ _ run path
    refine ⟨by rw [stackPointer,stackPointer,h.sp,h'.sp],?_⟩
    intro k _ pos trial prior member
    cases k <;> simp [RequestEnd.nextLookup,RequestEnd.updated,ending,LookupAdvance.route] at member
  exact aux _ same.ending_eq (c'.retire u') en' run'

end Discv5.OnPong.RISCV64
