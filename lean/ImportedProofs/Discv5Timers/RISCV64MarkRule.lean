import ImportedProofs.Discv5Timers.RISCV64ClockRule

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

theorem set_pending (entry : Guard p base initial s)
    (g : Space l d (reserve l code))
    (linear : Linear p l (reserve l code))
    (set : OrdinaryWrite (put (busyState base s) .nextPC (fallPC base 65))
      (node l j+108) (p.physical (node l j+108)) 1)
    (after : Guard p base initial (markFlag p base (node l j) s))
    (grant : OrdinaryWordWrite (put (addDelayState base i.now (markFlag p base (node l j) s))
      .nextPC (fallPC base 69)) (node l j+128) (p.physical (node l j+128)))
    (h : Pinned p base l i code initial (.pending j) s) (args : Args l i allocated s (.pending j)) :
    Pass c (.pending j) s (some .checkRefresh) := by
  obtain ⟨peer,bound⟩ := args
  have flag : Cell l (node l j+108) 1 := node_cell g.valid bound 108 1 (by decide) (by decide)
  have stamp : Cell l (node l j+128) 8 := node_cell g.valid bound 128 8 (by decide) (by decide)
  have align := node_aligned g.valid linear.aligned bound
  obtain ⟨path,_,pc,_,sp,st,clock,work⟩ := mark_run entry h.pc peer h.clock
    set after grant align
  let u := markFlag p base (node l j) s
  let t := markState p base (node l j) i.now s
  have safe := stable_mark p base (node l j) i.now s
  have first : RequestDispatch.Store l (reserve l code) (ramView p s) (ramView p u) (node l j+108) 1 1 :=
    RequestDispatch.RISCV64.store1 s _ 1 (linear.mapped g flag (by decide) (Nat.mod_one _))
  have last : RequestDispatch.Store l (reserve l code) (ramView p u) (ramView p t)
      (node l j+128) 8 (i.now+30000) :=
    RequestDispatch.RISCV64.store8 u _ _ (linear.mapped g stamp (by decide) align)
  refine local_step (op := .pending j) trivial path (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.pending j _ ?_⟩ ⟨h.move pc safe sp st clock work ?_,trivial⟩
  · exact (RequestEnd.write_byte g first).append (RequestEnd.write_word g last)
  · exact fun q hit => (saved_edit g stamp last q hit).trans (saved_edit g flag first q hit)

end Discv5.Timers.RISCV64
