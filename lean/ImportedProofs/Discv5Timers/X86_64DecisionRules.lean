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

theorem inspect_step (entry : SaveEntry initial) (canon : Canonical initial)
    (h : Pinned l i code initial (.check j) s) (row : RequestRow l j s)
    (data : RequestView l i (byteView s.mem) j)
    : Pass auth c (.check j) s
        (some (if (i.request j).expired i.now then .retire j else .nextRequest j)) := by
  obtain ⟨path,pc,m,answer⟩ := inspect_run (i.request j) entry h.pc row.1 h.clock
    data.marker (fun live => (by rw [byteView_read64]; exact data.deadline live))
    (fun due => data.received due) (canon 22)
  obtain ⟨safe,sp,st,ptr,count,clock,_,work⟩ := stable_inspect initial.rip (i.request j) i.now s
  have nextRow : RequestRow l j (inspectState initial.rip i.now (i.request j) s) :=
    ⟨ptr.trans row.1,count.trans row.2⟩
  refine read_step (op := .check j) trivial rfl path m ?_
  by_cases due : (i.request j).expired i.now
  · rw [if_pos due] at pc ⊢
    exact ⟨h.move pc safe sp st clock work (by rw [memory_eq m]; exact fun _ _ => rfl),nextRow,answer due⟩
  · rw [if_neg due] at pc ⊢
    exact ⟨h.move pc safe sp st clock work (by rw [memory_eq m]; exact fun _ _ => rfl),nextRow⟩

theorem alarm_step (entry : SaveEntry initial) (canon : Canonical initial)
    (h : Pinned l i code initial .checkPing s)
    (read : (byteView s.mem).read64 (l.state+160) = i.nextPing) :
    Pass auth c .checkPing s (some (if pingDue i then .armPing else .checkRefresh)) := by
  obtain ⟨path,pc,held⟩ := alarm_run i entry h.pc (canon 60)
    h.ptr h.clock (by rw [byteView_read64]; exact read)
  refine read_step (op := .checkPing) trivial rfl path held.memory ?_
  by_cases due : pingDue i
  · rw [if_pos due] at pc ⊢
    exact ⟨h.hold pc (stable_alarm _ _ _) held,trivial⟩
  · rw [if_neg due] at pc ⊢
    exact ⟨h.hold pc (stable_alarm _ _ _) held,trivial⟩

theorem refreshGate_step (entry : SaveEntry initial) (canon : Canonical initial)
    (h : Pinned l i code initial .checkRefresh s)
    (read : (byteView s.mem).read64 (l.state+168) = i.nextRefresh) :
    Pass auth c .checkRefresh s (some (if refreshDue i then .armRefresh else .lookups)) := by
  obtain ⟨path,pc,held⟩ := refreshGate_run i entry h.pc (canon 71)
    h.ptr h.clock (by rw [byteView_read64]; exact read)
  refine read_step (op := .checkRefresh) trivial rfl path held.memory ?_
  by_cases due : refreshDue i
  · rw [if_pos due] at pc ⊢
    exact ⟨h.hold pc (stable_refreshGate _ _ _) held,trivial⟩
  · rw [if_neg due] at pc ⊢
    exact ⟨h.hold pc (stable_refreshGate _ _ _) held,trivial⟩

theorem winner_step (entry : SaveEntry initial) (canon : Canonical initial)
    (h : Pinned l i code initial .testPeer s) (arg : Args l i allocated s .testPeer)
    (valid : ∀ k < NodeFind.slotCount, node l k ≠ 0) :
    Pass auth c .testPeer s (some (match oldest i NodeFind.slotCount with
      | none => .checkRefresh
      | some j => .ping j)) := by
  obtain ⟨path,pc,held⟩ := winner_run (i := i) (table := l.state+2096) entry h.pc (canon 60) arg valid
  refine read_step (op := .testPeer) trivial rfl path held.memory ?_
  cases hit : oldest i NodeFind.slotCount with
  | none =>
    rw [if_pos hit] at pc
    exact ⟨h.hold pc (stable_winner _ _ _) held,trivial⟩
  | some j =>
    rw [if_neg (show oldest i NodeFind.slotCount ≠ none by rw [hit]; exact nofun)] at pc
    refine ⟨h.hold pc (stable_winner _ _ _) held,?_⟩
    simp only [Args,bestBefore,hit] at arg
    exact held.bestEq.trans arg

theorem allocation_step (entry : SaveEntry initial) (canon : Canonical initial)
    (h : Pinned l i code initial (.allocation j) s) (arg : Args l i allocated s (.allocation j)) :
    Pass auth c (.allocation j) s (some (if allocated then .pending j else .checkRefresh)) := by
  obtain ⟨peer,bound,answer,status,zero⟩ := arg
  obtain ⟨path,pc,held⟩ := allocated_run entry h.pc (canon 60) status
  refine read_step (op := .allocation j) trivial rfl path held.memory ?_
  cases free : allocated
  · rw [if_pos (zero.mpr free)] at pc
    exact ⟨h.hold pc (stable_allocated _ _ _) held,trivial⟩
  · have nz : answer ≠ 0 := fun e => Bool.noConfusion (free.symm.trans (zero.mp e))
    rw [if_neg nz] at pc
    exact ⟨h.hold pc (stable_allocated _ _ _) held,held.bestEq.trans peer,bound⟩

end Discv5.Timers.X86_64
