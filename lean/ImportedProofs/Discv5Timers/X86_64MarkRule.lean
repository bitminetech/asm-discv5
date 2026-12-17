import ImportedProofs.Discv5Timers.X86_64ClockRule

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}

variable {d : SendMessage.Input}

theorem set_pending (entry : SaveEntry initial)
    (g : Space l d (reserve l code))
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (h : Pinned l i code initial (.pending j) s) (args : Args l i allocated s (.pending j)) :
    Pass auth c (.pending j) s (some .checkRefresh) := by
  obtain ⟨peer,bound⟩ := args
  have flag : Cell l (node l j+108) 1 := node_cell g.valid bound 108 1 (by decide) (by decide)
  have stamp : Cell l (node l j+128) 8 := node_cell g.valid bound 128 8 (by decide) (by decide)
  obtain ⟨path,pc,_,sp,st,clock,work⟩ := mark_run entry h.pc peer h.clock
    (cell_disjoint g image flag) (cell_disjoint g image stamp)
  let u := markFlag initial.rip (node l j) s
  let t := markState initial.rip (node l j) i.now s
  have safe := stable_mark initial.rip (node l j) i.now s
  have first : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView u.mem) (node l j+108) 1 1 :=
    RequestDispatch.X86_64.store1 s.mem _ 1
  have last : RequestDispatch.Store l (reserve l code) (byteView u.mem) (byteView t.mem)
      (node l j+128) 8 (i.now+30000) :=
    RequestDispatch.X86_64.store8 u.mem _ _
  refine local_step (op := .pending j) trivial path (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.pending j _ ?_⟩ ⟨h.move pc safe sp st clock work ?_,trivial⟩
  · exact (RequestEnd.write_byte g first).append (RequestEnd.write_word g last)
  · exact fun q hit => (saved_edit g stamp last q hit).trans (saved_edit g flag first q hit)

end Discv5.Timers.X86_64
