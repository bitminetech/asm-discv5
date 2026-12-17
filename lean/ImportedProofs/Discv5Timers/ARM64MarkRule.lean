import ImportedProofs.Discv5Timers.ARM64ClockRule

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

variable {d : SendMessage.Input}

theorem set_pending (entry : SaveEntry initial)
    (g : Space l d (reserve l code))
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (set : s.mem.canWrite (node l j+108) 1 = true)
    (grant : s.mem.canWrite (node l j+128) 8 = true)
    (h : Pinned l i code initial (.pending j) s) (args : Args l i allocated s (.pending j)) :
    Pass c (.pending j) s (some .checkRefresh) := by
  obtain ⟨peer,bound⟩ := args
  have flag : Cell l (node l j+108) 1 := node_cell g.valid bound 108 1 (by decide) (by decide)
  have stamp : Cell l (node l j+128) 8 := node_cell g.valid bound 128 8 (by decide) (by decide)
  have apart := cell_disjoint g image flag 0 (by decide)
  rw [BitVec.add_zero] at apart
  obtain ⟨path,pc,_,sp,st,clock,work⟩ := mark_run entry h.pc peer h.clock
    set grant apart (cell_disjoint g image stamp)
  let u := markFlag initial.pc (node l j) s
  let t := markState initial.pc (node l j) i.now s
  have safe := stable_mark initial.pc (node l j) i.now s
  have first : RequestDispatch.Store l (reserve l code) s.mem u.mem (node l j+108) 1 1 :=
    RequestDispatch.ARM64.store1 s.mem _ 1
  have last : RequestDispatch.Store l (reserve l code) u.mem t.mem
      (node l j+128) 8 (i.now+30000) :=
    RequestDispatch.ARM64.store8 u.mem _ _
  refine local_step (op := .pending j) trivial path (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.pending j _ ?_⟩ ⟨h.move pc safe sp st clock work ?_,trivial⟩
  · exact (RequestEnd.write_byte g first).append (RequestEnd.write_word g last)
  · exact fun q hit => (saved_edit g stamp last q hit).trans (saved_edit g flag first q hit)

end Discv5.Timers.ARM64
