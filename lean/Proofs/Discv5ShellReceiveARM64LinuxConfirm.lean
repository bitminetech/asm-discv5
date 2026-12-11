import Proofs.Discv5ShellReceiveARM64LinuxPollDispatch

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def confirmClockEntry (s t : State) : State :=
  (t.writeReg64 .lr (s.pc + 148)).setPC (clockBase s.pc)

def afterConfirmClock (c : Discv5.ShellNow.ARM64.Linux.Completion) (s t : State) : State :=
  Discv5.ShellNow.ARM64.Linux.terminal c (confirmClockEntry s t)

theorem confirm_clock_call {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (position : t.pc = pcAt s.pc 36) (c : Discv5.ShellNow.ARM64.Linux.Completion) :
    ∃ trace, Replay s t trace [.clock c] (afterConfirmClock c s t) ∧
      trace.length ≤ 18 ∧ Frame s (afterConfirmClock c s t) ∧
      Discv5.ShellNow.ARM64.Linux.ABI (confirmClockEntry s t) (afterConfirmClock c s t) ∧
      (afterConfirmClock c s t).readReg64 .x0 = Discv5.ShellNow.reference c.reply := by
  have branch : (userProgram s.pc).evalInst (.bl (-848#64)) t = confirmClockEntry s t := by
    change (t.writeReg64 .lr (t.pc + 4)).setPC (t.pc + (-848#64)) = _
    rw [position]
    change (t.writeReg64 .lr (s.pc + 144#64 + 4#64)).setPC (s.pc + 144#64 + (-848#64)) =
      (t.writeReg64 .lr (s.pc + 148#64)).setPC (s.pc - 704#64)
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    have link : 144#64 + 4#64 = 148#64 := by decide +kernel
    have target : 144#64 + (-848#64) = -704#64 := by decide +kernel
    rw [link, target]
  have jump := retire e stable (i := 36) position running (by decide +kernel) (by decide) branch
  let u := confirmClockEntry s t
  have clockFrame : Frame s u := stable
  have checked := clock_entry e (t := u) clockFrame running rfl stack (.inr rfl)
  obtain ⟨v, path, _, bound, unique⟩ := ARM64.Linux.discv5_shell_now.equal.termination c u checked
  have native := Discv5.ShellNow.ARM64.Linux.execute c checked
  have same := unique _ _ native
  have childBound : (Discv5.ShellNow.ARM64.Linux.trace c u).length ≤ 17 := by
    rw [same.2]
    exact bound
  have pcOutside : u.pc ≠ continuation s := by
    intro atReturn
    apply e.returnOutside (clockCode s) (by simp [executableRegions])
    rw [← atReturn]
    have first := Discv5.Bucket.ARM64.offset_in
      (e.regions (clockCode s) (by simp [executableRegions])) (i := 0) (by change 0 < 68; decide)
    change (clockCode s).Contains (clockBase s.pc + 0#64) at first
    rwa [BitVec.add_zero] at first
  have call := Replay.clock (owner := s) c rfl pcOutside (.inr rfl) stack checked native (.done _)
  refine ⟨_, jump.append call, ?_,
    clock_frame e clockFrame running rfl stack (.inr rfl) native,
    ARM64.Linux.discv5_shell_now.equal.abi c u _ _ checked native,
    ARM64.Linux.discv5_shell_now.equal.reference c u _ _ checked native⟩
  simp only [List.length_append, List.length_map, List.length_nil, List.length_cons, Nat.add_zero]
  omega

def confirmLoaded (t : State) (deadline : UInt64) : State :=
  (t.writeReg64 (.gpr 10) deadline.toBitVec).advancePC

def confirmCompared (t : State) (deadline : UInt64) : State :=
  let u := confirmLoaded t deadline
  (u.setPState (Discv5.Model.Closer.ARM64.compareFlags (t.readReg64 .x0) deadline.toBitVec)).advancePC

def confirmDecide (t : State) (deadline : UInt64) : State :=
  ((confirmCompared t deadline).writeReg64 (.gpr 9) 0).advancePC

theorem confirm_compare {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (deadlineAddress : t.readReg64 (.gpr 20) = (deadlineWord s).base)
    (position : t.pc = pcAt s.pc 37) :
    ∃ trace, Replay s t trace [] (confirmDecide t deadline) ∧
      trace.length = 3 ∧ (confirmDecide t deadline).pc = pcAt s.pc 40 ∧
      ConditionHolds .CS (confirmDecide t deadline).pstate =
        decide (deadline.toNat ≤ (t.readReg64 .x0).toNat) := by
  obtain ⟨trace, load, one⟩ := deadline_load e stable running deadlineAddress (i := 37) position 10 (by decide +kernel)
  have p38 : (confirmLoaded t deadline).pc = pcAt s.pc 38 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have compare : (userProgram s.pc).evalInst (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 10) .LSL 0)
      (confirmLoaded t deadline) = confirmCompared t deadline :=
    Discv5.Action.ARM64.compare_gpr s.pc (confirmLoaded t deadline) .x0 (.gpr 10)
  have cmp := retire e (u := confirmLoaded t deadline) (i := 38) stable p38 running
    (by decide +kernel) (by decide) compare
  have p39 : (confirmCompared t deadline).pc = pcAt s.pc 39 := by
    change (confirmLoaded t deadline).pc + 4#64 = _
    rw [p38]
    exact pc_step (by decide)
  have zero : (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 0 0)
      (confirmCompared t deadline) = confirmDecide t deadline := rfl
  have mov := retire e (u := confirmCompared t deadline) (i := 39) stable p39 running
    (by decide +kernel) (by decide) zero
  have p40 : (confirmDecide t deadline).pc = pcAt s.pc 40 := by
    change (confirmCompared t deadline).pc + 4#64 = _
    rw [p39]
    exact pc_step (by decide)
  refine ⟨_, (load.append cmp).append mov, ?_, p40, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, one]
  · exact Discv5.ChallengeFind.ARM64.compare_cs (t.readReg64 .x0) deadline.toBitVec


def confirmExpired (s t : State) : State := t.setPC (pcAt s.pc 76)

def noRemaining (s t : State) : State :=
  ((t.setPC (pcAt s.pc 41)).writeReg64 (.gpr 22) 0).advancePC

def noTimer (s t : State) : State := ((noRemaining s t).writeReg64 .x2 0).advancePC

def confirmUnarmed (s t : State) : State := (noTimer s t).setPC (pcAt s.pc 21)

theorem confirm_expired {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 40)
    (reached : ConditionHolds .CS t.pstate = true) :
    ∃ trace, Replay s t trace [] (confirmExpired s t) ∧ trace.length = 1 := by
  have target : conditionDest t .CS 144 = pcAt s.pc 76 := by
    unfold conditionDest
    rw [reached, if_pos rfl, position]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  exact conditional e stable running position .CS 144 (by decide +kernel) target

theorem confirm_unarmed {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 40)
    (notYet : ConditionHolds .CS t.pstate = false) :
    ∃ trace, Replay s t trace [] (confirmUnarmed s t) ∧ trace.length = 4 := by
  have target : conditionDest t .CS 144 = pcAt s.pc 41 := by
    unfold conditionDest
    rw [notYet, if_neg Bool.false_ne_true, position]
    change pcAt s.pc 40 + 4#64 = _
    exact pc_step (by decide)
  obtain ⟨trace, branch, one⟩ := conditional e stable running position .CS 144 (by decide +kernel) target
  let p := t.setPC (pcAt s.pc 41)
  have clearRemaining := retire e (u := p) (i := 41) stable rfl running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 22) 0 0) p = noRemaining s t from rfl)
  have at42 : (noRemaining s t).pc = pcAt s.pc 42 := pc_step (by decide)
  have clearTimeout := retire e (u := noRemaining s t) (i := 42) stable at42 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ .x2 0 0) (noRemaining s t) = noTimer s t from rfl)
  have at43 : (noTimer s t).pc = pcAt s.pc 43 := by
    change (noRemaining s t).pc + 4#64 = _
    rw [at42]
    exact pc_step (by decide)
  have back : (userProgram s.pc).evalInst (.b (-88#64)) (noTimer s t) = confirmUnarmed s t := by
    change (noTimer s t).setPC ((noTimer s t).pc + (-88#64)) = (noTimer s t).setPC (pcAt s.pc 21)
    rw [at43]
    change (noTimer s t).setPC (s.pc + 172#64 + (-88#64)) = (noTimer s t).setPC (s.pc + 84#64)
    rw [BitVec.add_assoc, show 172#64 + (-88#64) = 84#64 from by decide +kernel]
  have loop := retire e (u := noTimer s t) (i := 43) stable at43 running (by decide +kernel) (by decide) back
  exact ⟨_, ((branch.append clearRemaining).append clearTimeout).append loop, by
    simp only [List.length_append, List.length_cons, List.length_nil, one]⟩

end Discv5.ShellReceive.ARM64.Linux
