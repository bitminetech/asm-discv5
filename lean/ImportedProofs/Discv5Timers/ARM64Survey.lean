import ImportedProofs.Discv5Timers.ARM64Seek

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Track (initial origin s : State) (table : Word) (i : Input) (j : Nat) : Prop where
  pc : Cursor initial (position (peerPoint j)) s
  memory : s.mem = origin.mem
  stackEq : s.sp = origin.sp
  stateEq : s.readReg64 (.gpr 19) = origin.readReg64 (.gpr 19)
  scratchEq : s.readReg64 (.gpr 28) = origin.readReg64 (.gpr 28)
  ptr : s.readReg64 (.gpr 20) = entryAt table 448 j
  count : s.readReg64 (.gpr 21) = remaining NodeFind.slotCount j
  winner : s.readReg64 (.gpr 23) = bestBefore i table j
  clock : s.readReg64 (.gpr 22) = i.now

theorem Survey.transfer {origin s : State} {table : Word} {i : Input}
    (g : Survey origin table i) (mem : s.mem = origin.mem) : Survey s table i := by
  refine ⟨g.valid,?_,?_,?_,?_,?_,?_⟩
  · rw [mem]; exact g.marker
  · rw [mem]; exact g.flag
  · rw [mem]; exact g.time
  · rw [mem]; exact g.memberGrant
  · rw [mem]; exact g.flagGrant
  · rw [mem]; exact g.checkGrant

def scanTrace (base table : Word) (i : Input) (j : Nat) :=
  seekTrace base table i j ++ peerLoopTrace base

theorem scan_run {initial origin s : State} {i : Input} {table : Word} {j : Nat}
    (entry : SaveEntry initial)
    (g : Survey origin table i) (lt : j < NodeFind.slotCount)
    (atSlot : Track initial origin s table i j) :
    ∃ t, Replay initial.pc (continuation initial) s (scanTrace initial.pc table i j) t ∧
      Track initial origin t table i (j+1) := by
  have pc := atSlot.pc
  rw [peerPoint,if_pos lt] at pc
  obtain ⟨first,c,h⟩ := seek_run entry pc
    (g.transfer atSlot.memory) lt atSlot.ptr atSlot.winner atSlot.clock
  obtain ⟨last,d,ptr,count,mem⟩ := peer_iteration entry c lt
    (h.slotEq.trans atSlot.ptr) (h.countEq.trans atSlot.count)
  refine ⟨_,first.append last,d,mem.trans (h.memory.trans atSlot.memory),
    ?_,?_,?_,ptr,count,?_,?_⟩
  · exact h.stackEq.trans atSlot.stackEq
  · exact h.stateEq.trans atSlot.stateEq
  · exact h.scratchEq.trans atSlot.scratchEq
  · exact h.bestEq
  · exact h.nowEq.trans atSlot.clock

theorem survey_run {initial origin : State} {i : Input} {table : Word} {n : Nat}
    (entry : SaveEntry initial)
    (g : Survey origin table i)
    (start : Track initial origin origin table i 0) (le : n ≤ NodeFind.slotCount) :
    ∃ t, Replay initial.pc (continuation initial) origin ((List.range n).flatMap (scanTrace initial.pc table i)) t ∧
      Track initial origin t table i n := by
  induction n with
  | zero => exact ⟨origin,.done _,start⟩
  | succ j ih =>
    obtain ⟨s,prev,atSlot⟩ := ih (Nat.le_of_lt le)
    obtain ⟨t,step,next⟩ := scan_run entry g le atSlot
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨t,prev.append step,next⟩

end Discv5.Timers.ARM64
