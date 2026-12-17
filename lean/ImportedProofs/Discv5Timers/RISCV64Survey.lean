import ImportedProofs.Discv5Timers.RISCV64Seek

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Track (base : Word) (origin s : Machine) (table : Word) (i : Input) (j : Nat) : Prop where
  kept : Kept origin s
  pc : s.regs.get? .PC = some (sitePC base (position (peerPoint j)))
  memory : s.mem = origin.mem
  stackEq : s.regs.get? .x2 = origin.regs.get? .x2
  stateEq : s.regs.get? .x9 = origin.regs.get? .x9
  scratchEq : s.regs.get? .x26 = origin.regs.get? .x26
  ptr : s.regs.get? .x18 = some (entryAt table 448 j)
  count : s.regs.get? .x19 = some (remaining NodeFind.slotCount j)
  winner : s.regs.get? .x21 = some (bestBefore i table j)
  clock : s.regs.get? .x20 = some (i.now)

theorem Survey.transfer {p : Placement} {origin s : Machine} {table : Word} {i : Input}
    (g : Survey p origin table i) (kept : Kept origin s) (mem : s.mem = origin.mem) : Survey p s table i := by
  refine ⟨g.valid,?_,?_,?_,?_,?_,?_⟩
  · unfold view; rw [mem]; exact g.marker
  · unfold view; rw [mem]; exact g.flag
  · unfold view; rw [mem]; exact g.time
  · exact fun k hk t kt e => g.memberGrant k hk t (kept.trans kt) (e.trans mem)
  · exact fun k hk t kt e => g.flagGrant k hk t (kept.trans kt) (e.trans mem)
  · exact fun k hk t kt e => g.checkGrant k hk t (kept.trans kt) (e.trans mem)

def scanTrace (base table : Word) (i : Input) (j : Nat) :=
  seekTrace base table i j ++ (nextPeerTrace base ++ morePeersTrace base)

theorem scan_run {p : Placement} {base stop : Word} {origin s : Machine} {i : Input} {table : Word} {j : Nat}
    (region : ∀ t, Kept origin t → t.mem = origin.mem → Ready p t base stop)
    (g : Survey p origin table i) (lt : j < NodeFind.slotCount)
    (atSlot : Track base origin s table i j) :
    ∃ t, BodyReplay base stop s (scanTrace base table i j) t ∧
      Track base origin t table i (j+1) := by
  have pc := atSlot.pc
  rw [peerPoint,if_pos lt] at pc
  have ready : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop :=
    fun t h e => region t (atSlot.kept.trans h) (e.trans atSlot.memory)
  obtain ⟨first,ku,c,h⟩ := seek_run ready pc
    (g.transfer atSlot.kept atSlot.memory) lt atSlot.ptr atSlot.winner atSlot.clock
  obtain ⟨last,kt,d,ptr,count,mem⟩ := peer_iteration (fun v a e => ready v (ku.trans a) (e.trans h.memory)) c lt
    (h.slotEq.trans atSlot.ptr) (h.countEq.trans atSlot.count)
  refine ⟨_,first.append last,atSlot.kept.trans (ku.trans kt),d,mem.trans (h.memory.trans atSlot.memory),
    ?_,?_,?_,ptr,count,?_,?_⟩
  all_goals simp (disch := decide) only [morePeersState,nextPeerState,branch_reg,advance_other]
  · exact h.stackEq.trans atSlot.stackEq
  · exact h.stateEq.trans atSlot.stateEq
  · exact h.scratchEq.trans atSlot.scratchEq
  · exact h.bestEq
  · exact h.nowEq.trans atSlot.clock

theorem survey_run {p : Placement} {base stop : Word} {origin : Machine} {i : Input} {table : Word} {n : Nat}
    (region : ∀ t, Kept origin t → t.mem = origin.mem → Ready p t base stop)
    (g : Survey p origin table i)
    (start : Track base origin origin table i 0) (le : n ≤ NodeFind.slotCount) :
    ∃ t, BodyReplay base stop origin ((List.range n).flatMap (scanTrace base table i)) t ∧
      Track base origin t table i n := by
  induction n with
  | zero => exact ⟨origin,.done _,start⟩
  | succ j ih =>
    obtain ⟨s,prev,atSlot⟩ := ih (Nat.le_of_lt le)
    obtain ⟨t,step,next⟩ := scan_run region g le atSlot
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨t,prev.append step,next⟩

end Discv5.Timers.RISCV64
