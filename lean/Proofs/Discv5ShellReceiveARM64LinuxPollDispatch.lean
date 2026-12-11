import Proofs.Discv5ShellReceiveARM64LinuxPollReturn

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def pollErrorArm (base : Address) (t : State) : State :=
  (checkedErrno t).setPC (pcAt base 75)

def pollAcceptedArm (base : Address) (t : State) : State :=
  ((checkedErrno t).setPC (pcAt base 33)).writeReg64 (.gpr 9) 0 |>.advancePC

def pollDeliveryArm (base : Address) (t : State) : State :=
  (pollAcceptedArm base t).setPC (pcAt base 44)

def pollExpiredArm (base : Address) (t : State) : State :=
  (pollAcceptedArm base t).setPC (pcAt base 76)

def pollConfirmArm (base : Address) (t : State) : State :=
  (pollAcceptedArm base t).setPC (pcAt base 36)

theorem poll_error_check {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (position : t.pc = pcAt s.pc 31)
    (carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = true) :
    ∃ trace, Replay s t trace [] (pollErrorArm s.pc t) ∧ trace.length = 2 := by
  obtain ⟨trace, cmn, one⟩ := check_errno e stable running position (by decide +kernel)
  have at32 : (checkedErrno t).pc = pcAt s.pc 32 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have target : conditionDest (checkedErrno t) .CS 172 = pcAt s.pc 75 := by
    unfold conditionDest
    change (if (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c
      then (checkedErrno t).pc + (172 : Address) else _) = _
    rw [carry, if_pos rfl, at32]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  obtain ⟨more, jump, also⟩ := conditional e (t := checkedErrno t) stable running at32
    .CS 172 (by decide +kernel) target
  exact ⟨_, cmn.append jump, by simp only [List.length_append, one, also]⟩

theorem poll_accept_check {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (position : t.pc = pcAt s.pc 31)
    (carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = false) :
    ∃ trace, Replay s t trace [] (pollAcceptedArm s.pc t) ∧ trace.length = 3 := by
  obtain ⟨trace, cmn, one⟩ := check_errno e stable running position (by decide +kernel)
  have at32 : (checkedErrno t).pc = pcAt s.pc 32 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have target : conditionDest (checkedErrno t) .CS 172 = pcAt s.pc 33 := by
    unfold conditionDest
    change (if (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c
      then _ else (checkedErrno t).pc + 4#64) = _
    rw [carry, if_neg Bool.false_ne_true, at32]
    exact pc_step (by decide)
  obtain ⟨more, fall, also⟩ := conditional e (t := checkedErrno t) stable running at32
    .CS 172 (by decide +kernel) target
  let at33 := (checkedErrno t).setPC (pcAt s.pc 33)
  have clear : (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 9) 0 0) at33 =
    pollAcceptedArm s.pc t := rfl
  have quiet := retire e (i := 33) (u := at33) stable rfl running (by decide +kernel) (by decide) clear
  exact ⟨_, (cmn.append fall).append quiet, by simp only [List.length_append, one, also, List.length_cons, List.length_nil]⟩

private theorem poll_accepted_position (base : Address) (t : State) :
    (pollAcceptedArm base t).pc = pcAt base 34 := by
  change pcAt base 33 + 4#64 = _
  exact pc_step (by decide)

theorem poll_when_ready {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (ready : t.readReg64 .x0 = 1) :
    ∃ trace, Replay s (pollAcceptedArm s.pc t) trace []
      (pollDeliveryArm s.pc t) ∧ trace.length = 1 := by
  let u := pollAcceptedArm s.pc t
  have position : u.pc = pcAt s.pc 34 := poll_accepted_position s.pc t
  have target : cbDest u true .x0 40 = pcAt s.pc 44 := by
    have one : u.readReg64 .x0 = 1 := ready
    unfold cbDest
    rw [one, position]
    change pcAt s.pc 34 + (40 : Address) = _
    simp only [pcAt, BitVec.add_assoc]
    rfl
  exact compare_branch e (t := u) stable running position true .x0 40 (by decide +kernel) target

theorem poll_when_zero {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (zero : t.readReg64 .x0 = 0) :
    let u := (pollAcceptedArm s.pc t).setPC (pcAt s.pc 35)
    ∃ trace, Replay s (pollAcceptedArm s.pc t) trace [] u ∧ trace.length = 1 := by
  let u := pollAcceptedArm s.pc t
  have position : u.pc = pcAt s.pc 34 := poll_accepted_position s.pc t
  have target : cbDest u true .x0 40 = pcAt s.pc 35 := by
    have raw : u.readReg64 .x0 = 0#64 := zero
    unfold cbDest
    rw [raw, position]
    change pcAt s.pc 34 + 4#64 = _
    exact pc_step (by decide)
  exact compare_branch e (t := u) stable running position true .x0 40 (by decide +kernel) target

theorem poll_zero_deadline {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (left : t.readReg64 (.gpr 22) = 0) :
    let u := (pollAcceptedArm s.pc t).setPC (pcAt s.pc 35)
    ∃ trace, Replay s u trace [] (pollExpiredArm s.pc t) ∧ trace.length = 1 := by
  let u := (pollAcceptedArm s.pc t).setPC (pcAt s.pc 35)
  have target : cbDest u false (.gpr 22) 164 = pcAt s.pc 76 := by
    have still : u.readReg64 (.gpr 22) = 0#64 := left
    unfold cbDest
    rw [still]
    change pcAt s.pc 35 + (164 : Address) = _
    simp only [pcAt, BitVec.add_assoc]
    rfl
  exact compare_branch e (t := u) stable running rfl false (.gpr 22) 164 (by decide +kernel) target

theorem poll_recheck_deadline {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (left : t.readReg64 (.gpr 22) ≠ 0) :
    let u := (pollAcceptedArm s.pc t).setPC (pcAt s.pc 35)
    ∃ trace, Replay s u trace [] (pollConfirmArm s.pc t) ∧ trace.length = 1 := by
  let u := (pollAcceptedArm s.pc t).setPC (pcAt s.pc 35)
  have target : cbDest u false (.gpr 22) 164 = pcAt s.pc 36 := by
    have still : u.readReg64 (.gpr 22) ≠ 0#64 := left
    unfold cbDest
    rw [beq_eq_false_iff_ne.mpr still]
    change pcAt s.pc 35 + 4#64 = _
    exact pc_step (by decide)
  exact compare_branch e (t := u) stable running rfl false (.gpr 22) 164 (by decide +kernel) target

end Discv5.ShellReceive.ARM64.Linux
