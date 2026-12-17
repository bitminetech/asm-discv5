import ImportedProofs.Discv5Timers.ARM64Audit

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

theorem repeat_request (entry : SaveEntry initial)
    (lt : j < 32) (h : Pinned l i code initial (.nextRequest j) s) (row : RequestRow l j s) :
    Pass c (.nextRequest j) s (some (requestPoint (j+1))) := by
  obtain ⟨path,pc,ptr,count,m⟩ := request_iteration (table := l.state+233136)
    entry h.pc lt row.1 row.2
  obtain ⟨safe,sp,st,clock,work⟩ := stable_loopRequest initial.pc (request l j)
    (remaining 32 j) (remaining 32 (j+1)) s
  refine read_step (op := .nextRequest j) trivial rfl path m ?_
  exact request_step (h.move pc safe sp st clock work (by rw [memory_eq m]; exact fun _ _ => rfl)) ⟨ptr,count⟩

theorem repeat_lookup (entry : SaveEntry initial)
    (lt : j < 4) (h : Pinned l i code initial (.nextLookup j) s) (row : LookupRow l j s) :
    Pass c (.nextLookup j) s (some (lookupPoint (j+1))) := by
  obtain ⟨path,pc,ptr,count,m⟩ := lookup_iteration (table := l.state+238000)
    entry h.pc lt row.1 row.2
  obtain ⟨safe,sp,st,clock,work⟩ := stable_loopLookup initial.pc (lookup l j)
    (remaining 4 j) (remaining 4 (j+1)) s
  refine read_step (op := .nextLookup j) trivial rfl path m ?_
  exact lookup_step (h.move pc safe sp st clock work (by rw [memory_eq m]; exact fun _ _ => rfl)) ⟨ptr,count⟩

theorem begin_lookups (entry : SaveEntry initial)
    (h : Pinned l i code initial .lookups s) :
    Pass c .lookups s (some (.advance 0)) := by
  obtain ⟨path,pc,ptr,count,m,sp,st,clock,work⟩ := lookup_seed_run entry h.pc h.ptr
  have safe := stable_lookups initial.pc l.state s
  refine read_step (op := .lookups) trivial rfl path m ?_
  refine ⟨h.move pc safe sp st clock work (by rw [memory_eq m]; exact fun _ _ => rfl),?_,count⟩
  simpa [lookup,entryAt] using ptr

end Discv5.Timers.ARM64
