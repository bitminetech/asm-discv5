import ImportedProofs.Discv5Timers.X86_64Seek

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Track (initial origin s : Cpu) (table : Word) (i : Input) (j : Nat) : Prop where
  pc : Cursor initial (position (peerPoint j)) s
  memory : s.mem = origin.mem
  stackEq : s.regs.rsp = origin.regs.rsp
  stateEq : s.regs.rbx = origin.regs.rbx
  scratchEq : s.regs.r15 = origin.regs.r15
  ptr : s.regs.rbp = entryAt table 448 j
  count : s.regs.r12 = remaining NodeFind.slotCount j
  winner : s.regs.r14 = bestBefore i table j
  clock : s.regs.r13 = i.now

theorem Survey.transfer {origin s : Cpu} {table : Word} {i : Input}
    (g : Survey origin table i) (mem : s.mem = origin.mem) : Survey s table i := by
  refine ⟨g.valid,?_,?_,?_⟩
  · rw [mem]; exact g.marker
  · rw [mem]; exact g.flag
  · rw [mem]; exact g.time

def scanTrace (base table : Word) (i : Input) (j : Nat) :=
  seekTrace base table i j ++ peerLoopTrace base

theorem scan_run {initial origin s : Cpu} {i : Input} {table : Word} {j : Nat}
    (entry : SaveEntry initial)
    (take : canonical (sitePC initial.rip 43) = true) (done : canonical (sitePC initial.rip 44) = true)
    (back : canonical (sitePC initial.rip 32) = true)
    (g : Survey origin table i) (lt : j < NodeFind.slotCount)
    (atSlot : Track initial origin s table i j) :
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial.rip table i j) t ∧
      Track initial origin t table i (j+1) := by
  have pc := atSlot.pc
  rw [peerPoint,if_pos lt] at pc
  obtain ⟨first,c,h⟩ := seek_run entry pc take done
    (g.transfer atSlot.memory) lt atSlot.ptr atSlot.winner atSlot.clock
  obtain ⟨last,d,ptr,count,mem⟩ := peer_iteration entry c lt
    (h.slotEq.trans atSlot.ptr) (h.countEq.trans atSlot.count) back
  refine ⟨_,first.append last,d,mem.trans (h.memory.trans atSlot.memory),
    ?_,?_,?_,ptr,count,?_,?_⟩
  · exact h.stackEq.trans atSlot.stackEq
  · exact h.stateEq.trans atSlot.stateEq
  · exact h.scratchEq.trans atSlot.scratchEq
  · exact h.bestEq
  · exact h.nowEq.trans atSlot.clock

theorem survey_run {initial origin : Cpu} {i : Input} {table : Word} {n : Nat}
    (entry : SaveEntry initial)
    (take : canonical (sitePC initial.rip 43) = true) (done : canonical (sitePC initial.rip 44) = true)
    (back : canonical (sitePC initial.rip 32) = true)
    (g : Survey origin table i)
    (start : Track initial origin origin table i 0) (le : n ≤ NodeFind.slotCount) :
    ∃ t, Replay initial.rip (continuation initial) origin ((List.range n).flatMap (scanTrace initial.rip table i)) t ∧
      Track initial origin t table i n := by
  induction n with
  | zero => exact ⟨origin,.done _,start⟩
  | succ j ih =>
    obtain ⟨s,prev,atSlot⟩ := ih (Nat.le_of_lt le)
    obtain ⟨t,step,next⟩ := scan_run entry take done back g le atSlot
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨t,prev.append step,next⟩

end Discv5.Timers.X86_64
