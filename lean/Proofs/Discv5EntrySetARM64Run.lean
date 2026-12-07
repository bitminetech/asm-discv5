import Proofs.Discv5EntrySetARM64Final

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 11500
set_option maxHeartbeats 2800000

structure BodyEnd (s t : State) (o : Outcome) : Prop where
  pc : t.pc = sitePC s.pc (if o = .full then 73 else 71)
  live : t.status = .Running
  sp : t.sp = (stack s).base
  mem : t.mem = outputMemory s o
  frame : DataFrame s t.mem
  saved : StackSnapshot s t.mem

def scanRetirement (s : State) : List Event :=
  prepareTrace s ++ tableRetirement s (input s).key 0 ((oldEntries s).map Discv5.EntrySet.Entry.key)

def placeRetirement (s : State) (i : Nat) : List Event :=
  ([57,58,59,60].map (marked s)) ++ installTrace s i

def reserveRetirement (s : State) (i : Nat) : List Event :=
  if i = count s then [38,39,40].map (marked s)
  else ([41,42,43].map (marked s)) ++ shiftRetirement s (count s) (count s-i)

def bodyRetirement (s : State) (o : Outcome) : List Event :=
  scanRetirement s ++ match o with
    | .full => if chosen s = count s then [38,39].map (marked s) else [41,42].map (marked s)
    | .replaced i => placeRetirement s i
    | .inserted i => reserveRetirement s i ++
      [marked s 55, .caller ⟨sitePC s.pc 56, none, some (countAddress s, 8)⟩] ++ placeRetirement s i

theorem body_execution {s : State} (copy : CheckedCopy) (entry : Entry s) :
    ∃ t events, Replay s.pc (continuation s) s events t ∧
      BodyEnd s t (decideUpdate (oldEntries s) (input s).key) ∧
      events = bodyRetirement s (decideUpdate (oldEntries s) (input s).key) := by
  obtain ⟨u, scanTrace, first, setup, scanEq⟩ := scan_execution entry
  rw [outcome_native]
  by_cases equal : matched s = true
  · rw [if_pos equal]
    have here : u.pc = sitePC s.pc 57 := by simpa only [scanTarget, if_pos equal] using setup.pc
    have fit := Nat.lt_of_lt_of_le (chosen_found equal) entry.countBound
    obtain ⟨t, trace, run, pc, live, sp, mem, frame, traceEq⟩ :=
      install_execution copy entry fit setup.context here setup.live setup.sp setup.frame
    rw [setup.mem] at mem
    exact ⟨t, _, first.append run, ⟨pc,live,sp,mem,frame,mem.symm ▸ install_stack entry (fun _ _ => rfl) fit⟩, by rw [scanEq, traceEq]; rfl⟩
  · rw [if_neg equal]
    have chosenFit := chosen_bound s
    by_cases room : count s < capacity
    · rw [if_pos room]
      have fit : chosen s < capacity := Nat.lt_of_le_of_lt chosenFit room
      have prep : ∃ v trace, Replay s.pc (continuation s) u trace v ∧ v.pc = sitePC s.pc 55 ∧
          Context s v (chosen s) ∧ v.status = .Running ∧ v.sp = (stack s).base ∧
          v.mem = shiftTail s (count s) (count s - chosen s) (spilled s) ∧
          v.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s) ∧ DataFrame s v.mem ∧ trace = reserveRetirement s (chosen s) := by
        by_cases append : chosen s = count s
        · have at38 : u.pc = sitePC s.pc 38 := by simpa only [scanTarget, if_neg equal, if_pos append] using setup.pc
          obtain ⟨v, trace, run, pc, regs, live, mem, sp, countReg, traceEq⟩ :=
            append_to_count entry at38 setup.live setup.frame setup.context setup.occupancy room
          refine ⟨v, trace, run, pc, regs, live, sp.trans setup.sp, ?_, countReg, mem.symm ▸ setup.frame, by rw [traceEq, reserveRetirement, if_pos append]⟩
          rw [append, Nat.sub_self, shiftTail]
          exact mem.trans setup.mem
        · have at41 : u.pc = sitePC s.pc 41 := by simpa only [scanTarget, if_neg equal, if_neg append] using setup.pc
          obtain ⟨v, trace, run, pc, regs, live, mem, sp, countReg, frame, traceEq⟩ :=
            insert_to_count copy entry at41 setup.live setup.frame setup.context setup.occupancy setup.sp room chosenFit
          rw [setup.mem] at mem
          exact ⟨v, trace, run, pc, regs, live, sp.trans setup.sp, mem, countReg, frame, by rw [traceEq, reserveRetirement, if_neg append]⟩
      obtain ⟨v, staging, pre, pc, regs, live, sp, mem, countReg, frame, prepEq⟩ := prep
      obtain ⟨writeCount, context, countFrame, countMem⟩ := count_execution entry regs pc live frame countReg
      let w := countStored s.pc v
      obtain ⟨t, trace, run, finalPC, finalLive, finalSP, finalMem, finalFrame, finalEq⟩ :=
        install_execution (u:=w) copy entry fit context rfl live sp countFrame
      rw [countMem, mem] at finalMem
      have preserved : StackSnapshot s (outputMemory s (.inserted (chosen s))) :=
        install_stack entry (count_stack entry (shifted_stack entry (fun _ _ => rfl) _ _ room)) fit
      exact ⟨t, _, first.append (pre.append (writeCount.append run)),
        ⟨finalPC, finalLive, finalSP, finalMem, finalFrame, finalMem.symm ▸ preserved⟩,
        by rw [scanEq, prepEq, finalEq]; simp only [bodyRetirement, scanRetirement, placeRetirement, List.append_assoc]⟩
    · rw [if_neg room]
      have small := entry.countBound
      change count s ≤ 16 at small
      have over : capacity ≤ (u.readReg64 (.gpr 25)).toNat := by
        rw [setup.occupancy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact Nat.le_of_not_gt room
      by_cases append : chosen s = count s
      · have at38 : u.pc = sitePC s.pc 38 := by simpa only [scanTarget, if_neg equal, if_pos append] using setup.pc
        let v := capacityState s.pc 40 u
        have here : v.pc = sitePC s.pc 73 := by unfold v capacityState capacityTarget compareCapacity; rw [if_pos over]; rfl
        exact ⟨v, _, first.append (append_capacity entry setup.frame setup.live at38),
          ⟨here, setup.live, setup.sp, setup.mem, setup.frame, fun a _ => congrArg (·.cells a) setup.mem⟩, by rw [scanEq, bodyRetirement, if_pos append]; rfl⟩
      · have at41 : u.pc = sitePC s.pc 41 := by simpa only [scanTarget, if_neg equal, if_neg append] using setup.pc
        let v := capacityState s.pc 43 u
        have here : v.pc = sitePC s.pc 73 := by unfold v capacityState capacityTarget compareCapacity; rw [if_pos over]; rfl
        exact ⟨v, _, first.append (insertion_capacity entry setup.frame setup.live at41),
          ⟨here, setup.live, setup.sp, setup.mem, setup.frame, fun a _ => congrArg (·.cells a) setup.mem⟩, by rw [scanEq, bodyRetirement, if_neg append]; rfl⟩

structure Run (s t : State) (events : List Event) : Prop where
  completed : Completed s t events
  stack : t.sp = s.sp
  kept : Nonvolatile s t
  memory : t.mem = outputMemory s (decideUpdate (oldEntries s) (input s).key)
  frame : DataFrame s t.mem
  trace : events = bodyRetirement s (decideUpdate (oldEntries s) (input s).key) ++
    finalRetirement s (decideUpdate (oldEntries s) (input s).key)
  code : t.readReg64 .x0 = returnCode (decideUpdate (oldEntries s) (input s).key)

theorem executed {s : State} (copy : CheckedCopy) (entry : Entry s) :
    ∃ t events, Run s t events := by
  obtain ⟨u, body, first, stop, bodyEq⟩ := body_execution copy entry
  obtain ⟨t, tail, last, pc, sp, live, kept, mem, code, tailEq⟩ :=
    status_prefix entry stop.frame stop.live _ stop.pc stop.sp stop.saved
  exact ⟨t, body ++ tail, ⟨⟨first.append last, pc, live⟩, sp, kept, mem.trans stop.mem, mem.symm ▸ stop.frame, by rw [bodyEq, tailEq], code⟩⟩

end Discv5.EntrySet.ARM64
