import Proofs.Discv5EntrySetARM64ShiftLoop
import Proofs.Discv5EntrySetARM64Store

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

def compareCapacity (base : Address) (s : State) (next : Site) : State :=
  (s.setPState (compareFlags (s.readReg64 (.gpr 25)) 16)).setPC (sitePC base next)

private theorem capacity_compare {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    {i next : Site} (pc : s.pc = sitePC initial.pc i)
    (op : instructions[i.val]! = .addSubImm .W64 .SUBS .xzr (.gpr 25) 16 false)
    (advance : sitePC initial.pc i + 4#64 = sitePC initial.pc next) :
    Replay initial.pc (continuation initial) s [marked initial i] (compareCapacity initial.pc s next) := by
  have effect : (program initial.pc).evalInst instructions[i.val]! s = compareCapacity initial.pc s next := by
    rw [op]
    change (s.setPState (compareFlags (s.readReg64 (.gpr 25)) 16)).setPC (s.pc + 4#64) = _
    rw [pc, advance]
    rfl
  have retired := retire_body entry i (frame.caller_image entry) live pc effect
  rw [op] at retired
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, none, none⟩] _ at retired
  rwa [pc] at retired

def capacityTarget (room : Site) (s : State) : Site :=
  if capacity ≤ (s.readReg64 (.gpr 25)).toNat then 73 else room

def capacityState (base : Address) (room : Site) (s : State) : State :=
  compareCapacity base s (capacityTarget room s)

theorem append_capacity {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 38) :
    Replay initial.pc (continuation initial) s [marked initial 38, marked initial 39]
      (capacityState initial.pc 40 s) := by
  let mid := compareCapacity initial.pc s 39
  have cmp := capacity_compare (i := 38) (next := 39) entry frame live pc rfl (site_add _ _ _ _ (by decide))
  have br := retire_branch (u := mid) entry (frame.caller_image entry) live 39 73 40 rfl .CS 136 rfl
    (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
  have take : ConditionHolds .CS mid.pstate = decide (capacity ≤ (s.readReg64 (.gpr 25)).toNat) :=
    compare_carry _ _
  rw [take] at br
  simpa only [capacityState, capacityTarget, compareCapacity, decide_eq_true_eq, State.setPC] using cmp.append br

theorem insertion_capacity {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 41) :
    Replay initial.pc (continuation initial) s [marked initial 41, marked initial 42]
      (capacityState initial.pc 43 s) := by
  let mid := compareCapacity initial.pc s 42
  have cmp := capacity_compare (i := 41) (next := 42) entry frame live pc rfl (site_add _ _ _ _ (by decide))
  have br := retire_branch (u := mid) entry (frame.caller_image entry) live 42 73 43 rfl .CS 124 rfl
    (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
  have take : ConditionHolds .CS mid.pstate = decide (capacity ≤ (s.readReg64 (.gpr 25)).toNat) :=
    compare_carry _ _
  rw [take] at br
  simpa only [capacityState, capacityTarget, compareCapacity, decide_eq_true_eq, State.setPC] using cmp.append br

def countStored (base : Address) (s : State) : State :=
  let u := writeAt s 25 (s.readReg64 (.gpr 25) + 1) (sitePC base 56)
  storeAt u (s.mem.write64 (s.readReg64 (.gpr 19) + BitVec.ofNat 64 countOffset)
    (s.readReg64 (.gpr 25) + 1)) (sitePC base 57)

theorem increment_count {initial s : State} (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 55) (state : s.readReg64 (.gpr 19) = stateAddress initial) :
    Replay initial.pc (continuation initial) s
      [marked initial 55, .caller ⟨sitePC initial.pc 56, none, some (countAddress initial, 8)⟩]
      (countStored initial.pc s) ∧ DataFrame initial (countStored initial.pc s).mem := by
  let u := writeAt s 25 (s.readReg64 (.gpr 25) + 1) (sitePC initial.pc 56)
  have bump := add_immediate_at (i := 55) (next := 56) entry (frame.caller_image entry) live pc 25 25 1 rfl
    (site_add _ _ _ _ (by decide))
  have eff : u.readReg64 (.gpr 19) + 496#64 = countAddress initial := by
    change s.readReg64 (.gpr 19) + 496#64 = _
    rw [state]
    rfl
  have valid := entry.readValid (table initial) (by simp [readRegions])
  have span : Span (table initial) (countAddress initial) 8 := by
    intro i hi
    exact Discv5.Bucket.ARM64.offset_in (region := table initial) (i := i) valid (by change i < 8 + capacity * slotSize; omega)
  have authority : u.mem.canWrite (countAddress initial) 8 = true := by
    have slice := write_piece u.mem (table initial) (off := 0) (width := 8)
      (by decide : 0 + 8 ≤ 8 + capacity * slotSize) frame.tableWrite
    simpa [piece, table] using slice
  obtain ⟨stored, nextFrame⟩ := store_word_at (s := u) (i := 56) (next := 57) entry frame live rfl
    25 19 496#64 (countAddress initial) eff rfl (site_add _ _ _ _ (by decide)) authority span
  have address : countAddress initial = s.readReg64 (.gpr 19) + BitVec.ofNat 64 countOffset := by
    rw [state]; rfl
  have tailMem : s.mem.write64 (countAddress initial) (s.readReg64 (.gpr 25) + 1) =
      (countStored initial.pc s).mem := by
    change s.mem.write64 (countAddress initial) (s.readReg64 (.gpr 25) + 1) =
      s.mem.write64 (s.readReg64 (.gpr 19) + BitVec.ofNat 64 countOffset) (s.readReg64 (.gpr 25) + 1)
    rw [address]
  have result := bump.append stored
  refine ⟨?_, tailMem ▸ nextFrame⟩
  unfold countStored
  simpa only [← address] using result

end Discv5.EntrySet.ARM64
