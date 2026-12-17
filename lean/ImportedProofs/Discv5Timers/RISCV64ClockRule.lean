import ImportedProofs.Discv5Timers.Fields
import ImportedProofs.Discv5Timers.RISCV64Audit

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

variable {d : SendMessage.Input}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)
open Discv5.StoreBE.RISCV64 (patchRAM)
open RequestDispatch.RISCV64 (Linear)

theorem set_ping (entry : Guard p base initial s)
    (g : Space l d (reserve l code))
    (linear : Linear p l (reserve l code))
    (grant : OrdinaryWordWrite (put (plusSecondState base i.now s) .nextPC (fallPC base 36))
      (l.state+160) (p.physical (l.state+160)))
    (after : Guard p base initial (pingDeadlineState p base l.state i.now s))
    (h : Pinned p base l i code initial .armPing s) :
    Pass c .armPing s (some (.scan 0)) := by
  have area : Cell l (l.state+160) 8 := cell g.valid 160 8 (by decide) (by decide)
  have align : (l.state+160).toNat % 8 = 0 :=
    cell_aligned g.valid linear.aligned 160 (by decide) (by decide)
  obtain ⟨path,_,pc,m,sp,st,clock,work⟩ := pingDeadline_run entry h.pc h.ptr h.clock
    grant align
  let u := pingDeadlineState p base l.state i.now s
  have safe := stable_pingDeadline p base l.state i.now s
  obtain ⟨tail,_,atSlot,m',sp',st',clock',work'⟩ := seed_run (i := i) after pc
    (st.trans h.ptr) (clock.trans h.clock)
  let t := candidatesState base l.state u
  have last := stable_seed base l.state u
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p t)
      (l.state+160) 8 (i.now+1000) := by
    rw [memory_eq m' p]
    exact RequestDispatch.RISCV64.store8 s _ _ (linear.mapped g area (by decide) align)
  refine local_step (op := .armPing) trivial (path.append tail) (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.nextPing (RequestEnd.write_word g write)⟩ ?_
  exact ⟨h.move atSlot.pc (safe.trans last) (sp'.trans sp) (st'.trans st)
    (clock'.trans clock) (work'.trans work) (saved_edit g area write),
    atSlot.ptr,atSlot.count,atSlot.winner⟩

theorem set_refresh (entry : Guard p base initial s)
    (g : Space l d (reserve l code))
    (linear : Linear p l (reserve l code))
    (grant : OrdinaryWordWrite (put (nextRefreshState base i.now s) .nextPC (fallPC base 76))
      (l.state+168) (p.physical (l.state+168)))
    (h : Pinned p base l i code initial .armRefresh s) :
    Pass c .armRefresh s (some .start) := by
  have area : Cell l (l.state+168) 8 := cell g.valid 168 8 (by decide) (by decide)
  have align : (l.state+168).toNat % 8 = 0 :=
    cell_aligned g.valid linear.aligned 168 (by decide) (by decide)
  obtain ⟨path,_,pc,m,sp,st,clock,work⟩ := refreshDeadline_run entry h.pc h.ptr h.clock
    grant align
  let u := refreshDeadlineState p base l.state i.now s
  have safe := stable_refreshDeadline p base l.state i.now s
  have write : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p u)
      (l.state+168) 8 (i.now+1800000) := by
    exact RequestDispatch.RISCV64.store8 s _ _ (linear.mapped g area (by decide) align)
  refine local_step (op := .armRefresh) trivial path (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.nextRefresh (RequestEnd.write_word g write)⟩ ?_
  exact ⟨h.move pc safe sp st clock work (saved_edit g area write),trivial⟩

end Discv5.Timers.RISCV64
