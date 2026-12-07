import Proofs.Discv5EntrySetARM64Scan
import Proofs.Discv5EntrySetARM64Reserve
import Proofs.Discv5EntrySetARM64Install
import Proofs.Discv5EntrySetARM64Restore

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt write_same write_other)
open Discv5.Bucket.ARM64 (Access savedBytes saved_length slot offset_in)
open Discv5.Copy.ARM64 (Within writeBytes_outside)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def chosen (s : State) : Nat := insertionIndex (oldEntries s) (input s).key
def matched (s : State) : Bool := (scan (input s).key (oldEntries s)).2

theorem chosen_bound (s : State) : chosen s ≤ count s := by
  have fit := insertionIndex_bound (oldEntries s) (input s).key
  unfold chosen
  exact (entries_count _ _ _ : (oldEntries s).length = count s) ▸ fit

theorem chosen_found {s : State} (same : matched s = true) :
    chosen s < count s := by
  have found := (scan_same (input s).key (oldEntries s)).mp same
  rw [scan_index] at found
  apply Classical.byContradiction
  intro no
  have length : (oldEntries s).length = count s := entries_count _ _ _
  have empty : (oldEntries s)[chosen s]? = none := List.getElem?_eq_none (by omega)
  change ((oldEntries s)[chosen s]?).map Discv5.EntrySet.Entry.key = some (input s).key at found
  rw [empty] at found
  contradiction

theorem outcome_native (s : State) :
    decideUpdate (oldEntries s) (input s).key =
      (if matched s then Outcome.replaced (chosen s)
       else if count s < capacity then Outcome.inserted (chosen s) else Outcome.full) := by
  have same := scan_same (input s).key (oldEntries s)
  rw [scan_index] at same
  change (matched s = true ↔ ((oldEntries s)[chosen s]?).map Discv5.EntrySet.Entry.key = some (input s).key) at same
  unfold decideUpdate
  change (match (oldEntries s)[chosen s]? with
    | some old => if old.key = (input s).key then Outcome.replaced (chosen s)
        else if (oldEntries s).length < capacity then Outcome.inserted (chosen s) else Outcome.full
    | none => if (oldEntries s).length < capacity then Outcome.inserted (chosen s) else Outcome.full) = _
  rw [show (oldEntries s).length = count s from entries_count _ _ _]
  split
  · rename_i old available
    rw [available] at same
    by_cases equality : old.key = (input s).key
    · have yes := same.mpr (congrArg some equality)
      rw [if_pos equality, if_pos yes]
    · have no : matched s ≠ true := fun hit => equality (Option.some.inj (same.mp hit))
      rw [if_neg equality, if_neg no]
  · rename_i absent
    rw [absent] at same
    have no : matched s ≠ true := fun hit => by cases same.mp hit
    rw [if_neg no]

def Context (initial t : State) (i : Nat) : Prop :=
  t.readReg64 (.gpr 19) = stateAddress initial ∧ t.readReg64 (.gpr 20) = (keyLoan initial).base ∧
  t.readReg64 (.gpr 21) = initial.readReg64 .x2 ∧ t.readReg64 (.gpr 22) = (valueLoan initial).base ∧
  t.readReg64 (.gpr 23) = initial.readReg64 .x4 ∧ t.readReg64 (.gpr 24) = BitVec.ofNat 64 i

theorem Context.keep {initial s t : State} {i : Nat} (context : Context initial s i)
    (preserved : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) :
    Context initial t i :=
  ⟨(preserved 19 (by decide) (by decide)).trans context.1,
    (preserved 20 (by decide) (by decide)).trans context.2.1,
    (preserved 21 (by decide) (by decide)).trans context.2.2.1,
    (preserved 22 (by decide) (by decide)).trans context.2.2.2.1,
    (preserved 23 (by decide) (by decide)).trans context.2.2.2.2.1,
    (preserved 24 (by decide) (by decide)).trans context.2.2.2.2.2⟩

structure ScanEnd (s t : State) : Prop where
  pc : t.pc = sitePC s.pc (scanTarget (matched s) (chosen s) (count s))
  live : t.status = .Running
  mem : t.mem = spilled s
  sp : t.sp = (stack s).base
  context : Context s t (chosen s)
  occupancy : t.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s)
  frame : DataFrame s t.mem

theorem scan_execution {s : State} (entry : Entry s) :
    ∃ t trace, Replay s.pc (continuation s) s trace t ∧ ScanEnd s t ∧
      trace = prepareTrace s ++ tableRetirement s (input s).key 0 ((oldEntries s).map Discv5.EntrySet.Entry.key) := by
  let u := scanReady s
  have frame : DataFrame s u.mem := setup_frame entry
  have spilledMem : u.mem = spilled s := move_memory s
  have stable : StableTable s u := by
    constructor
    · intro a inside
      rw [spilledMem]
      unfold spilled
      exact stack_prefix_outside entry (Nat.le_of_eq (saved_length s 6))
        (fun owns => entry.stackApart (table s) (by simp) a owns inside)
    · intro a inside
      exact frame.outside a (fun hit => entry.stackApart (keyLoan s) (by simp) a hit inside)
        (fun hit => entry.tableApart (keyLoan s) (by simp) a hit inside)
  have initialCount : u.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s)  := by
    change s.mem.read64 (countAddress s) = BitVec.ofNat 64 (s.mem.read64 (countAddress s)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ready : TableScan s u 0 := ⟨rfl, entry.running, frame, stable, rfl, rfl,
    (by change s.readReg64 .x2 = BitVec.ofNat 64 (s.readReg64 .x2).toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), rfl, initialCount⟩
  obtain ⟨t, trace, run, pc, live, mem, sp, index, traceEq, saved⟩ := table_scan entry (count s) ready (by omega) (by simp)
  have indexRef := scan_index (input s).key (oldEntries s)
  simp only [List.drop_zero, Nat.zero_add] at pc index
  change (scan (input s).key (oldEntries s)).1 = chosen s at indexRef
  rw [indexRef] at pc index
  exact ⟨t, _, (prepare entry).append run,
    ⟨pc, live, mem.trans spilledMem, sp,
      ⟨saved 19 (by decide) (by decide) (by decide), saved 20 (by decide) (by decide) (by decide),
       saved 21 (by decide) (by decide) (by decide), saved 22 (by decide) (by decide) (by decide),
       saved 23 (by decide) (by decide) (by decide), index⟩,
      (saved 25 (by decide) (by decide) (by decide)).trans initialCount, mem.symm ▸ frame⟩, by simpa only [List.drop_zero] using congrArg (prepareTrace s ++ ·) traceEq⟩

end Discv5.EntrySet.ARM64
