import Proofs.Discv5ShellSendX86_64WindowsDatagram
import Proofs.Discv5ShellSendX86_64WindowsArgs

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)
open Discv5.ShellSockaddr.X86_64 (shift_span)
open Discv5.ShellSend.X86_64.Linux (actionRegion context)

set_option maxRecDepth 4000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

def argumentSite (n : Nat) (fit : n < 7) : Site :=
  .wrapper ⟨23 + n, by change 23 + n < 45; omega⟩

def argPC (base : Val) (n : Nat) : Val :=
  base + BitVec.ofNat 64 windowsOffsets[23 + n]!

theorem argument_instruction (i : Fin 7) : (argumentSite i i.isLt).instruction =
      ([⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩,
        ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩,
        ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩,
        ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩,
        ⟨.lea .q .rdx {base := some .rbp, disp := 56}, 4⟩,
        ⟨.mov .d (.reg .r8) (.mem {base := some .rbp, disp := 48}), 4⟩,
        ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] : List Instr)[i.val]! := by revert i; decide +kernel

theorem argument_step {base : Val} (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n < 7)
    (pc : s.rip = argPC base n) :
    let t := step (argumentSite n fit).instruction s
    t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.rip = argPC base (n + 1) ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rw [argument_instruction ⟨n, fit⟩]
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [argPC, windowsOffsets, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip,
      Cpu.setReg, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit,
      Oracle.draw, Regs.set, Ea.addr, Ea.offset, pc, BitVec.add_assoc]

theorem argument_access {initial s : Cpu} (n : Nat) (fit : n < 7)
    (pc : s.rip = argPC initial.rip n)
    (sp : s.regs.rsp = localSP initial) (context : s.regs.rbx = initial.regs.rdi) (action : s.regs.rbp = initial.regs.rsi) :
    Observation.ordinary (observe s (argumentSite n fit).instruction) =
      argumentObservation initial n := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rw [argument_instruction ⟨n, fit⟩]
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [observe, argumentObservation, ordinaryAt, argPC, windowsOffsets, pc, sp, context, action,
      Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc]

/-- Symbolic execution of each of the seven argument instructions, in order. -/
def argPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => if h : n < 7 then step (argumentSite n h).instruction (argPrefix s n)
    else argPrefix s n

theorem argPrefix_complete (s : Cpu) : argPrefix s 7 = argumentSetup s := by
  simp [argPrefix, argumentSetup, argumentSite, Site.instruction]

theorem argument_frame {api g table socket act initial s}
    (entry : ScopedEntry api g table socket act initial)
    (live : s.ms = none) (stable : Frame api initial s)
    (sp : s.regs.rsp = localSP initial) (n : Nat) (fit : n < 7) :
    Frame api initial (step (argumentSite n fit).instruction s) := by
  have slot (off : Nat) (fit : off ≤ 40) (v : Val) :
      ∀ a, ¬mayWrite api initial a →
        (s.mem.writeSize .q (localSP initial + BitVec.ofNat 64 off) v).read a = initial.mem.read a := by
    apply write_word_frame stable
    intro j hj
    exact .inl (stack_span entry (n := 232) (off := off) (i := j) (by decide) (by omega))
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rw [argument_instruction ⟨n, fit⟩]
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Frame, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip,
      Cpu.setReg, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Ea.addr, Ea.offset, sp]
  · exact slot 40 (by decide) (s.getReg .q .rax)
  · exact stable
  · exact slot 32 (by decide) (s.getReg .q .rcx)
  · exact stable
  · exact stable
  · exact stable
  · exact stable

theorem argue {api g table socket act initial s}
    (entry : ScopedEntry api g table socket act initial)
    (live : s.ms = none) (stable : Frame api initial s)
    (pc : s.rip = initial.rip + 94)
    (sp : s.regs.rsp = localSP initial) (context : s.regs.rbx = initial.regs.rdi) (action : s.regs.rbp = initial.regs.rsi) (n : Nat) (fit : n ≤ 7) :
    ∃ trace, Replay api g table socket initial.rip (continuation initial)
      .idle s trace [] .idle (argPrefix s n) ∧ trace.length = n ∧
      (argPrefix s n).ms = none ∧ Frame api initial (argPrefix s n) ∧
      (argPrefix s n).regs.rsp = s.regs.rsp ∧ (argPrefix s n).rip = argPC initial.rip n ∧
      (argPrefix s n).regs.rbx = initial.regs.rdi ∧ (argPrefix s n).regs.rbp = initial.regs.rsi ∧
      trace = argumentPrefixTrace initial n := by
  induction n with
  | zero => exact ⟨[], .empty _ _, rfl, live, stable, rfl, pc, context, action, rfl⟩
  | succ n ih =>
    have usable : n < 7 := by omega
    obtain ⟨trace, pre, length, oldLive, oldMem, oldSP, oldPC, oldContext, oldAction, observed⟩ := ih (by omega)
    have facts := argument_step (argPrefix s n) oldLive n usable oldPC
    have stableArg := oldMem
    have newMem := argument_frame entry oldLive stableArg (oldSP.trans sp) n usable
    have atPC : (argPrefix s n).rip = (argumentSite n usable).address initial.rip := oldPC
    have stepEq : step (argumentSite n usable).instruction (argPrefix s n) = argPrefix s (n + 1) := by
      simp [argPrefix, usable]
    have edge := entry.userStep stableArg (argumentSite n usable) atPC oldLive stepEq .idle
    rw [stepEq] at facts newMem
    refine ⟨_, pre.append (.extend edge (.empty _ _)), ?_, facts.1,
      newMem, facts.2.1.trans oldSP, facts.2.2.1, facts.2.2.2.1.trans oldContext,
      facts.2.2.2.2.trans oldAction, ?_⟩
    · simp [length]
    · rw [observed, argumentPrefixTrace]
      exact congrArg (fun o => argumentPrefixTrace initial n ++ [o])
        (argument_access n usable oldPC (oldSP.trans sp) oldContext oldAction)

theorem setup_arguments {api g table socket act initial s}
    (entry : ScopedEntry api g table socket act initial)
    (live : s.ms = none) (stable : Frame api initial s) (pc : s.rip = initial.rip + 94)
    (sp : s.regs.rsp = localSP initial) (context : s.regs.rbx = initial.regs.rdi) (action : s.regs.rbp = initial.regs.rsi) :
    ∃ trace, Replay api g table socket initial.rip (continuation initial)
      .idle s trace [] .idle (argumentSetup s) ∧ trace.length = 7 ∧
      (argumentSetup s).ms = none ∧ Frame api initial (argumentSetup s) ∧
      (argumentSetup s).regs.rsp = s.regs.rsp ∧ (argumentSetup s).rip = initial.rip + 123 ∧ trace = argumentTrace initial := by
  obtain ⟨trace, replay, length, live, same, sp, target, _, _, observed⟩ := argue entry live stable pc sp context action 7 (by decide)
  rw [argPrefix_complete] at replay live same sp target
  exact ⟨trace, replay, length, live, same, sp, target, observed⟩

theorem route_nonzero {socket : Socket} {endpoint : UDPEndpoint}
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) :
    BitVec.ofNat 64 (datagramLayout socket endpoint).length ≠ 0 := by
  intro zero
  have cases := sockaddr_length_cases socket endpoint
  rcases cases with h | h | h
  · exact nonempty h
  · rw [h] at zero
    exact (by decide : (16#64) ≠ 0) zero
  · rw [h] at zero
    exact (by decide : (28#64) ≠ 0) zero

end Discv5.ShellSend.X86_64.Windows
