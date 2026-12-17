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

theorem inspect_step (entry : Guard p base initial s)
    (h : Pinned p base l i code initial (.check j) s) (row : RequestRow l j s)
    (data : RequestView l i (ramView p s) j)
    (g0 : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (request l j+124))
    (g1 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (request l j+128))
    (g2 : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (request l j+137))
    : Pass c (.check j) s
        (some (if (i.request j).expired i.now then .retire j else .nextRequest j)) := by
  obtain ⟨path,_,pc,m,answer⟩ := inspect_run (i.request j) entry h.pc row.1 h.clock
    (congrArg (fun z : BitVec 8 => z.zeroExtend 64) (data.marker)) (fun live => (by rw [← view_word]; exact data.deadline live))
    (fun due => (congrArg (fun z : BitVec 8 => z.zeroExtend 64) (data.received due))) g0 g1 g2
  obtain ⟨safe,sp,st,ptr,count,clock,_,work⟩ := stable_inspect base (i.request j) i.now s
  have nextRow : RequestRow l j (inspectState base i.now (i.request j) s) :=
    ⟨ptr.trans row.1,count.trans row.2⟩
  refine read_step (op := .check j) trivial rfl path m ?_
  by_cases due : (i.request j).expired i.now
  · rw [if_pos due] at pc ⊢
    exact ⟨h.move pc safe sp st clock work (by rw [memory_eq m p]; exact fun _ _ => rfl),nextRow,answer due⟩
  · rw [if_neg due] at pc ⊢
    exact ⟨h.move pc safe sp st clock work (by rw [memory_eq m p]; exact fun _ _ => rfl),nextRow⟩

theorem alarm_step (entry : Guard p base initial s)
    (h : Pinned p base l i code initial .checkPing s)
    (read : (ramView p s).read64 (l.state+160) = i.nextPing)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.state+160)) :
    Pass c .checkPing s (some (if pingDue i then .armPing else .checkRefresh)) := by
  obtain ⟨path,_,pc,held⟩ := alarm_run i entry h.pc
    h.ptr h.clock (by rw [← view_word]; exact read) grant
  refine read_step (op := .checkPing) trivial rfl path held.memory ?_
  by_cases due : pingDue i
  · rw [if_pos due] at pc ⊢
    exact ⟨h.hold pc (stable_alarm _ _ _) held,trivial⟩
  · rw [if_neg due] at pc ⊢
    exact ⟨h.hold pc (stable_alarm _ _ _) held,trivial⟩

theorem refreshGate_step (entry : Guard p base initial s)
    (h : Pinned p base l i code initial .checkRefresh s)
    (read : (ramView p s).read64 (l.state+168) = i.nextRefresh)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.state+168)) :
    Pass c .checkRefresh s (some (if refreshDue i then .armRefresh else .lookups)) := by
  obtain ⟨path,_,pc,held⟩ := refreshGate_run i entry h.pc
    h.ptr h.clock (by rw [← view_word]; exact read) grant
  refine read_step (op := .checkRefresh) trivial rfl path held.memory ?_
  by_cases due : refreshDue i
  · rw [if_pos due] at pc ⊢
    exact ⟨h.hold pc (stable_refreshGate _ _ _) held,trivial⟩
  · rw [if_neg due] at pc ⊢
    exact ⟨h.hold pc (stable_refreshGate _ _ _) held,trivial⟩

theorem winner_step (entry : Guard p base initial s)
    (h : Pinned p base l i code initial .testPeer s) (arg : Args l i allocated s .testPeer)
    (valid : ∀ k < NodeFind.slotCount, node l k ≠ 0) :
    Pass c .testPeer s (some (match oldest i NodeFind.slotCount with
      | none => .checkRefresh
      | some j => .ping j)) := by
  obtain ⟨path,_,pc,held⟩ := winner_run (i := i) (table := l.state+2096) entry h.pc arg valid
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

theorem allocation_step (entry : Guard p base initial s)
    (h : Pinned p base l i code initial (.allocation j) s) (arg : Args l i allocated s (.allocation j)) :
    Pass c (.allocation j) s (some (if allocated then .pending j else .checkRefresh)) := by
  obtain ⟨peer,bound,answer,status,zero⟩ := arg
  obtain ⟨path,_,pc,held⟩ := allocated_run entry h.pc status
  refine read_step (op := .allocation j) trivial rfl path held.memory ?_
  cases free : allocated
  · rw [if_pos (zero.mpr free)] at pc
    exact ⟨h.hold pc (stable_allocated _ _ _) held,trivial⟩
  · have nz : answer ≠ 0 := fun e => Bool.noConfusion (free.symm.trans (zero.mp e))
    rw [if_neg nz] at pc
    exact ⟨h.hold pc (stable_allocated _ _ _) held,held.bestEq.trans peer,bound⟩

end Discv5.Timers.RISCV64
