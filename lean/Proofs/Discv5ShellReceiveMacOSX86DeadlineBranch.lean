import Proofs.Discv5ShellReceiveMacOSX86DeadlineLoad

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def deadlineJump (u : Cpu) (reg : GPR) (take : Bool) (yes no : Val) : Cpu :=
  (comparedDeadline u reg).setRip (if take then yes else no)

theorem deadline_guard {s u : Cpu} {exports : String → Val}
    (initial : Context s exports u) (outside : ReturnOutside s)
    (i j : Slot) (reg : GPR) (cc : Cc) (disp target next : Val) (take : Bool)
    (pc : u.rip = pcAt s.rip i)
    (a : instruction i = ⟨.bin .cmp .q (.reg .rdx) (.reg reg), 3⟩)
    (b : instruction j = ⟨.jcc cc disp, 6⟩)
    (mid : u.rip + 3 = pcAt s.rip j)
    (valid : canonical target = true)
    (dest : u.rip + 3 + 6#64 + disp = target)
    (fall : u.rip + 3 + 6#64 = next)
    (cond : cc.eval (Flags.sub .q u.regs.rdx (u.regs.get reg) u.flags) = take) :
    let v := deadlineJump u reg take target next
    ∃ trace, trace.length = 2 ∧ Segment s.rip (continuation s) u trace v ∧ Context s exports v := by
  let w := comparedDeadline u reg
  have p : w.rip = pcAt s.rip j := mid
  have first := actual_step initial.live (pc ▸ outside _) initial.stable.image _ pc
  have second := actual_step (s := w) initial.live (p ▸ outside _) initial.stable.image _ p
  rw [a, compare_deadline u reg initial.live] at first
  have execution : step ⟨.jcc cc disp, 6⟩ w = deadlineJump u reg take target next := by
    have d : w.rip + 6#64 + disp = target := dest
    have n : w.rip + 6#64 = next := fall
    have c : cc.eval w.flags = take := cond
    rw [step_jcc (s := w) (len := 6) cc disp initial.live (by intro; rw [d]; exact valid), c, d, n]
    rfl
  rw [b, execution] at second
  exact ⟨_, rfl, first.append second, initial.live, initial.forward, initial.stable, initial.stack,
    initial.socket, initial.event, initial.descriptor⟩

def afterHorizon (base : Val) (u : Cpu) :=
  deadlineJump u .rcx (decide (u.regs.rcx.toNat < u.regs.rdx.toNat)) (base + 677) (base + 54)

def afterDeadline (base : Val) (u : Cpu) :=
  deadlineJump u .rax (decide (u.regs.rdx.toNat ≤ u.regs.rax.toNat)) (base + 684) (base + 63)

theorem guard_horizon {s u : Cpu} {exports : String → Val}
    (initial : Context s exports u) (outside : ReturnOutside s)
    (pc : u.rip = pcAt s.rip 13) (valid : canonical (s.rip + 677) = true) :
    let v := afterHorizon s.rip u
    ∃ trace, trace.length = 2 ∧ Segment s.rip (continuation s) u trace v ∧ Context s exports v := by
  have start : u.rip = s.rip + 45#64 := pc
  apply deadline_guard initial outside 13 14 .rcx .a 623 _ _ _ pc
    (by decide +kernel) (by decide +kernel) _ valid
  · simp [start, BitVec.add_assoc]
  · simp [start, BitVec.add_assoc]
  · exact unsigned_above _ _ _
  · change u.rip + 3 = s.rip + 48#64
    rw [start, BitVec.add_assoc]; rfl

theorem guard_deadline {s u : Cpu} {exports : String → Val}
    (initial : Context s exports u) (outside : ReturnOutside s)
    (pc : u.rip = s.rip + 54) (valid : canonical (s.rip + 684) = true) :
    let v := afterDeadline s.rip u
    ∃ trace, trace.length = 2 ∧ Segment s.rip (continuation s) u trace v ∧ Context s exports v := by
  apply deadline_guard initial outside 15 16 .rax .be 621 _ _ _ pc
    (by decide +kernel) (by decide +kernel) _ valid
  · simp [pc, BitVec.add_assoc]
  · simp [pc, BitVec.add_assoc]
  · exact unsigned_below_or_equal _ _ _
  · change u.rip + 3 = s.rip + 57#64
    rw [pc, BitVec.add_assoc]; rfl

end Discv5.ShellReceive.MacOS.X86_64
