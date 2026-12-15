import Proofs.Discv5ShellReceiveMacOSX86ClockRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOSWait (WaitPlan plan)
open Discv5.ShellNow.X86_64.MacOS (Grants Replay Granted Entry)
abbrev ClockReply := Discv5.ShellNow.X86_64.MacOS.Completion

def readDeadline (u : Cpu) : Cpu :=
  {u with regs := {u.regs with rdx := u.mem.readSize .q u.regs.rbp}, rip := u.rip + 4}

def loadMaximum (u : Cpu) : Cpu :=
  {u with regs := {u.regs with rcx := maxMillisecond}, rip := u.rip + 10}

theorem deadline_moves (u : Cpu) (live : u.ms = none) :
    step (instruction 11) u = readDeadline u ∧ step (instruction 12) u = loadMaximum u := by
  have a : instruction 11 = ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp}), 4⟩ := by decide +kernel
  have b : instruction 12 = ⟨.mov .q (.reg .rcx) (.imm maxMillisecond), 10⟩ := by decide +kernel
  have mask (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
  rw [a, b]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Regs.get, Regs.set, Value.writeView, mask, wellFormed2, Operand.isMem, Ea.addr,
    Ea.offset, readDeadline, loadMaximum]

def deadlineInputs (u : Cpu) : Cpu := loadMaximum (readDeadline u)

theorem deadline_inputs {s u : Cpu} {exports : String → Val} {c : ClockReply}
    (post : ClockResult s exports c u) (outside : ReturnOutside s) :
    let v := deadlineInputs u
    ∃ trace, trace.length = 2 ∧ Segment s.rip (continuation s) u trace v ∧
      Context s exports v ∧ v.rip = pcAt s.rip 13 ∧ v.regs.rax = u.regs.rax ∧
      v.regs.rdx = deadlineValue s ∧ v.regs.rcx = maxMillisecond := by
  have pos : u.rip = s.rip + 31 := post.next
  have mid : (readDeadline u).rip = pcAt s.rip 12 := by
    change u.rip + 4 = s.rip + 35#64
    rw [pos, BitVec.add_assoc]; rfl
  have a := actual_step post.live (post.next ▸ outside _) post.stable.image _ post.next
  have b := actual_step (s := readDeadline u) post.live (mid ▸ outside _) post.stable.image _ mid
  rw [(deadline_moves u post.live).1] at a
  rw [(deadline_moves (readDeadline u) post.live).2] at b
  refine ⟨_, rfl, a.append b, ?_, ?_, rfl, post.deadline, rfl⟩
  · exact ⟨post.live, post.forward, post.stable, post.stack, post.socket, post.event, post.descriptor⟩
  · change u.rip + 4 + 10 = s.rip + 45#64
    simp [pos, BitVec.add_assoc]

def comparedDeadline (u : Cpu) (reg : GPR) : Cpu :=
  {u with rip := u.rip + 3, flags := Flags.sub .q u.regs.rdx (u.regs.get reg) u.flags}

theorem compare_deadline (u : Cpu) (reg : GPR) (live : u.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.reg reg), 3⟩ u = comparedDeadline u reg := by
  have mask (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Regs.get, mask, comparedDeadline]

end Discv5.ShellReceive.MacOS.X86_64
