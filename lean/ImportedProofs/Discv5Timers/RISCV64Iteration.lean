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

theorem repeat_request (entry : Guard p base initial s)
    (lt : j < 32) (h : Pinned p base l i code initial (.nextRequest j) s) (row : RequestRow l j s) :
    Pass c (.nextRequest j) s (some (requestPoint (j+1))) := by
  obtain ⟨path,_,pc,ptr,count,m⟩ := request_iteration (table := l.state+233136)
    entry h.pc lt row.1 row.2
  obtain ⟨safe,sp,st,clock,work⟩ := stable_loopRequest base (request l j)
    (remaining 32 j) (remaining 32 (j+1)) s
  refine read_step (op := .nextRequest j) trivial rfl path m ?_
  exact request_step (h.move pc safe sp st clock work (by rw [memory_eq m p]; exact fun _ _ => rfl)) ⟨ptr,count⟩

theorem repeat_lookup (entry : Guard p base initial s)
    (lt : j < 4) (h : Pinned p base l i code initial (.nextLookup j) s) (row : LookupRow l j s) :
    Pass c (.nextLookup j) s (some (lookupPoint (j+1))) := by
  obtain ⟨path,_,pc,ptr,count,m⟩ := lookup_iteration (table := l.state+238000)
    entry h.pc lt row.1 row.2
  obtain ⟨safe,sp,st,clock,work⟩ := stable_loopLookup base (lookup l j)
    (remaining 4 j) (remaining 4 (j+1)) s
  refine read_step (op := .nextLookup j) trivial rfl path m ?_
  exact lookup_step (h.move pc safe sp st clock work (by rw [memory_eq m p]; exact fun _ _ => rfl)) ⟨ptr,count⟩

theorem begin_lookups (entry : Guard p base initial s)
    (h : Pinned p base l i code initial .lookups s) :
    Pass c .lookups s (some (.advance 0)) := by
  obtain ⟨path,_,pc,ptr,count,m,sp,st,clock,work⟩ := lookup_seed_run entry h.pc h.ptr
  have safe := stable_lookups base l.state s
  refine read_step (op := .lookups) trivial rfl path m ?_
  refine ⟨h.move pc safe sp st clock work (by rw [memory_eq m p]; exact fun _ _ => rfl),?_,count⟩
  simpa [lookup,entryAt] using ptr

end Discv5.Timers.RISCV64
