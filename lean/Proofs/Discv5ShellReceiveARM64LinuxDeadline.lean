import Proofs.Discv5ShellReceiveARM64LinuxClock
import Proofs.Discv5ShellSockaddrARM64Step
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem read_deadline_word {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) :
    t.mem.read64 (deadlineWord s).base = deadline.toBitVec := by
  rw [← e.storedDeadline]
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j within
  apply frame_immutable e stable (r := deadlineWord s) (by simp)
  exact Discv5.Bucket.ARM64.offset_in (e.regions (deadlineWord s) (by simp [readableRegions])) within

theorem deadline_load {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (deadlineAddress : t.readReg64 (.gpr 20) = (deadlineWord s).base)
    {i : Slot} (position : t.pc = pcAt s.pc i) (dst : BitVec 5)
    (encoding : decoded i = some (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 20) 0))) :
    ∃ trace, Replay s t trace []
      ((t.writeReg64 (.gpr dst) deadline.toBitVec).advancePC) ∧ trace.length = 1 := by
  have grant : t.mem.canRead (t.readReg64 (.gpr 20) + 0#64) 8 = true := by
    rw [deadlineAddress, BitVec.add_zero]
    exact stable.2.2 _ _ (e.reads (deadlineWord s) (by simp [readableRegions]))
  have executed := Discv5.ShellSockaddr.ARM64.eval_load64 .linux s.pc t dst 20 0 grant
  change (userProgram s.pc).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 20) 0)) t =
    (t.writeReg64 (.gpr dst) (t.mem.read64 (t.readReg64 (.gpr 20) + 0#64))).advancePC at executed
  rw [deadlineAddress, BitVec.add_zero, read_deadline_word e stable] at executed
  exact ⟨_, retire e stable position running encoding (by intro eq; cases eq) executed (by
    change ReadLoan s t (t.readReg64 (.gpr 20) + 0#64) 8
    rw [deadlineAddress]
    exact read_loan e stable (r := deadlineWord s) (by simp [readableRegions]) (by change 8 ≤ 8; decide)), rfl⟩


def subtracted (t : State) : State :=
  let a := t.readReg64 (.gpr 9)
  let b := t.readReg64 .x0
  ((t.writeReg64 (.gpr 9) (a - b)).setPState (Discv5.Model.Closer.ARM64.compareFlags a b)).advancePC

def remainingAt (t : State) : State :=
  ((subtracted t).writeReg64 (.gpr 9) (BitVec.ofNat 64
    ((t.readReg64 (.gpr 9)).toNat - (t.readReg64 .x0).toNat))).advancePC

private theorem subtract_value (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem subtract_step (base : Address) (t : State) :
    (userProgram base).evalInst (.addSubShift .W64 .SUBS (.gpr 9) (.gpr 9) .x0 .LSL 0) t =
      subtracted t := by
  let a := t.readReg64 (.gpr 9)
  let b := t.readReg64 .x0
  change ((t.writeReg64 (.gpr 9) (AddWithCarry64 a (~~~(b <<< (0 : Nat))) true).1).setPState
    (AddWithCarry64 a (~~~(b <<< (0 : Nat))) true).2).advancePC = _
  rw [BitVec.shiftLeft_zero, subtract_value]
  rfl

private theorem remaining_step (base : Address) (t : State) :
    (userProgram base).evalInst (.condSelect .W64 .CSEL (.gpr 9) (.gpr 9) .xzr .HI) (subtracted t) =
      remainingAt t := by
  let a := t.readReg64 (.gpr 9)
  let b := t.readReg64 .x0
  change ((subtracted t).writeReg64 (.gpr 9) (if ConditionHolds .HI
    (Discv5.Model.Closer.ARM64.compareFlags a b) then a - b else 0#64)).advancePC = _
  rw [Discv5.ChallengeFind.ARM64.compare_hi]
  have selected : (if decide (b.toNat < a.toNat) then a - b else 0#64) =
      BitVec.ofNat 64 (a.toNat - b.toNat) := by
    by_cases above : b.toNat < a.toNat
    · rw [if_pos (decide_eq_true_eq.mpr above)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (Nat.le_of_lt above), BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by have := a.isLt; omega)).symm
    · rw [if_neg (fun h => above (decide_eq_true_eq.mp h)), show a.toNat - b.toNat = 0 by omega]
  rw [selected]
  rfl

theorem retire_remaining {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 10) :
    ∃ trace, Replay s t trace [] (remainingAt t) ∧ trace.length = 2 := by
  have sub := retire e stable (i := 10) position running (by decide +kernel) (by decide) (subtract_step s.pc t)
  have subPosition : (subtracted t).pc = pcAt s.pc 11 := by
    change t.pc + 4#64 = s.pc + 44#64
    rw [position]
    change s.pc + 40#64 + 4#64 = s.pc + 44#64
    rw [BitVec.add_assoc]; rfl
  have select := retire e (u := subtracted t) (i := 11) stable subPosition running (by decide +kernel)
    (by decide) (remaining_step s.pc t)
  exact ⟨_, sub.append select, rfl⟩

end Discv5.ShellReceive.ARM64.Linux
