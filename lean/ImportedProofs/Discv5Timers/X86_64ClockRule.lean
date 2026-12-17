import ImportedProofs.Discv5Timers.Fields
import ImportedProofs.Discv5Timers.X86_64Audit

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

theorem cell_disjoint {addr : Word} {size : Nat} (g : Space l d (reserve l code))
    (image : ∀ q, (callerCode initial).Contains q → code q) (area : Cell l addr size) :
    ∀ z < size, ¬ (callerCode initial).Contains (addr + BitVec.ofNat 64 z) :=
  fun z hz hit => outside_cell g area z hz (image _ hit)

theorem set_ping (entry : SaveEntry initial)
    (g : Space l d (reserve l code))
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (h : Pinned l i code initial .armPing s) :
    Pass auth c .armPing s (some (.scan 0)) := by
  have area : Cell l (l.state+160) 8 := cell g.valid 160 8 (by decide) (by decide)
  obtain ⟨path,pc,m,sp,st,clock,work⟩ := pingDeadline_run entry h.pc h.ptr h.clock
    (cell_disjoint g image area)
  let u := pingDeadlineState initial.rip l.state i.now s
  have safe := stable_pingDeadline initial.rip l.state i.now s
  obtain ⟨tail,atSlot,m',sp',st',clock',work'⟩ := seed_run (i := i) entry pc
    (st.trans h.ptr) (clock.trans h.clock)
  let t := candidatesState initial.rip u
  have last := stable_seed initial.rip l.state u
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView t.mem)
      (l.state+160) 8 (i.now+1000) := by
    rw [memory_eq m']
    exact RequestDispatch.X86_64.store8 s.mem _ _
  refine local_step (op := .armPing) trivial (path.append tail) (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.nextPing (RequestEnd.write_word g write)⟩ ?_
  exact ⟨h.move atSlot.pc (safe.trans last) (sp'.trans sp) (st'.trans st)
    (clock'.trans clock) (work'.trans work) (saved_edit g area write),
    atSlot.ptr,atSlot.count,atSlot.winner⟩

theorem set_refresh (entry : SaveEntry initial)
    (g : Space l d (reserve l code))
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (h : Pinned l i code initial .armRefresh s) :
    Pass auth c .armRefresh s (some .start) := by
  have area : Cell l (l.state+168) 8 := cell g.valid 168 8 (by decide) (by decide)
  obtain ⟨path,pc,m,sp,st,clock,work⟩ := refreshDeadline_run entry h.pc h.ptr h.clock
    (cell_disjoint g image area)
  let u := refreshDeadlineState initial.rip l.state i.now s
  have safe := stable_refreshDeadline initial.rip l.state i.now s
  have write : RequestDispatch.Store l (reserve l code) (byteView s.mem) (byteView u.mem)
      (l.state+168) 8 (i.now+1800000) := by
    exact RequestDispatch.X86_64.store8 s.mem _ _
  refine local_step (op := .armRefresh) trivial path (by intro e; cases e)
    ⟨_,fun _ _ => rfl,.nextRefresh (RequestEnd.write_word g write)⟩ ?_
  exact ⟨h.move pc safe sp st clock work (saved_edit g area write),trivial⟩

end Discv5.Timers.X86_64
