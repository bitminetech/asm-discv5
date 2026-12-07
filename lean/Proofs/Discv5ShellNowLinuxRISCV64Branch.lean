import Proofs.Discv5ShellNowLinuxRISCV64Prologue

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def selectedSlot (reply : Reply) : Slot :=
  match reply with
  | .time _ => 8
  | .error .. => 16

theorem status_zero (reply : Reply) : (reply.status = 0#64) ↔ publicOperands reply ≠ none := by
  cases reply with
  | time v => simp [Reply.status, publicOperands]
  | error errno positive bounded =>
    have status : (Reply.error errno positive bounded).status ≠ 0#64 := by
      intro h
      have eq : BitVec.ofNat 64 errno = 0#64 := BitVec.neg_eq_zero_iff.mp h
      have eqNat := congrArg BitVec.toNat eq
      have fits : errno < 2^64 := by omega
      simp [Nat.mod_eq_of_lt fits] at eqNat
      omega
    simp [status, publicOperands]

def testTrace (base : Address) : List Observation :=
  [plainObservation base 5, plainObservation base 6, plainObservation base 7]

theorem run_test {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (rf : Registers) (live : Cursor place initial 5 rf s)
    (zero : rf .zero = 0#64) (status : rf .a0 = c.reply.status)
    (stack : rf .stack = (timespec (sp initial)).base) (saved : rf .ra = link initial) :
    ∃ t r, Cursor place initial (selectedSlot c.reply) r t ∧ r .zero = 0#64 ∧ r .a0 = 0#64 ∧
      r .ra = link initial ∧ r .stack = (timespec (sp initial)).base ∧ t.mem = s.mem ∧
      Replay place c (pc initial) (sp initial) (link initial) s (testTrace (pc initial)) t := by
  have moved := step_register (c := c) entry 5 6 rf live (by decide) (straight_to _ _ _ rfl)
    .t0 (_ + _) (by decide)
    (run_binaryAdd _ _ (putNext_agrees live.known _) .t0 .zero .a0)
  obtain ⟨at6, mem5, step5⟩ := moved
  have cleared := step_register (c := c) entry 6 7 _ at6 (by decide) (straight_to _ _ _ rfl)
    .a0 (_ + 0#64) (by decide)
    (run_add _ _ (putNext_agrees at6.known _) .a0 .zero 0)
  obtain ⟨at7, mem6, step6⟩ := cleared
  let branchRegs := setReg (setReg rf .t0 (rf .zero + rf .a0)) .a0 (rf .zero + 0#64)
  let target := sitePC (pc initial) (selectedSlot c.reply)
  have x5 : branchRegs .t0 = c.reply.status := by simp [branchRegs, setReg, zero, status]
  have x0 : branchRegs .zero = 0#64 := by simp [branchRegs, setReg, zero]
  have fall := straight_to (pc initial) 7 8 rfl
  have jump : sitePC (pc initial) 7 + (30#13).signExtend 64 = sitePC (pc initial) 16 := by
    change pc initial + 18#64 + 30#64 = pc initial + 48#64
    rw [BitVec.add_assoc]
    rfl
  have targetEq : (if (branchRegs .t0 == branchRegs .zero) == false then
      sitePC (pc initial) 7 + (30#13).signExtend 64 else straight (pc initial) 7) = target := by
    rw [x5, x0, jump, fall]
    cases h : c.reply with
    | time v => simp [h, target, selectedSlot, Reply.status]
    | error errno positive bounded =>
      have different : c.reply.status ≠ 0#64 := by
        intro isZero
        exact ((status_zero c.reply).mp isZero) (by simp [h, publicOperands])
      have yes : ((c.reply.status == 0#64) == false) = true := by simp [different]
      have tested : (((Reply.error errno positive bounded).status == 0#64) == false) = true :=
        by simpa only [h] using yes
      rw [if_pos tested]
      simp only [target, h, selectedSlot]
  let s7 := put (GPR.a0.write (put
    (put (GPR.t0.write (put s .nextPC (straight (pc initial) 5)) (rf .zero + rf .a0))
      .PC (sitePC (pc initial) 6)) .nextPC (straight (pc initial) 6)) (rf .zero + 0#64))
    .PC (sitePC (pc initial) 7)
  let before := put s7 .nextPC (straight (pc initial) 7)
  let jumped := if (branchRegs .t0 == branchRegs .zero) == false
    then put before .nextPC (sitePC (pc initial) 7 + (30#13).signExtend 64) else before
  let t := put jumped .PC target
  have beforeKnown : agrees before branchRegs := putNext_agrees at7.known _
  have beforeStable := at7.stable.trans (put_stable s7 .nextPC (straight (pc initial) 7) rfl)
  have here : before.regs.get? .PC = some (sitePC (pc initial) 7) :=
    (read_put_other _ _ _ _ (by decide)).trans at7.atPC
  have aligned : Sail.BitVec.access (sitePC (pc initial) 7 + (30#13).signExtend 64) 0 = 0#1 :=
    by rw [jump]; exact site_halfword entry.codeAlignment 16
  have eff := run_branch before branchRegs beforeKnown .t0 .zero false 30 _ here
    (fun _ => aligned) (entry.ram.profile _ beforeStable).1
  have jumpKnown : agrees jumped branchRegs := by
    unfold jumped
    split
    · exact putNext_agrees beforeKnown _
    · exact beforeKnown
  have jumpStable : Stable place (pc initial) initial jumped := by
    unfold jumped
    split
    · exact beforeStable.trans (put_stable before .nextPC _ rfl)
    · exact beforeStable
  have jumpedMem : jumped.mem = before.mem := by unfold jumped; split <;> rfl
  have atNext : jumped.regs.get? .nextPC = some target := by
    rw [← targetEq]
    unfold jumped
    split
    · exact read_put _ _ _
    · exact read_put _ _ _
  have step7 := replay_next (c := c) entry 7 branchRegs at7 (by decide) target eff atNext
  refine ⟨t, branchRegs, ⟨jumpStable.trans (put_stable jumped .PC _ rfl),
    putPC_agrees jumpKnown _, read_put _ _ _⟩, x0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [branchRegs, setReg, zero]
  · simp [branchRegs, setReg, saved]
  · simp [branchRegs, setReg, stack]
  · exact jumpedMem.trans (mem6.trans mem5)
  · exact step5.append (step6.append step7)

end Discv5.ShellNow.LinuxRISCV64
