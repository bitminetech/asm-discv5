import Proofs.Discv5ShellReceiveX86_64LinuxDeliver
import Proofs.Discv5ShellNowX86_64LinuxPreserved

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def Ambient (s t : Cpu) : Prop :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧
    t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

theorem Ambient.refl (s : Cpu) : Ambient s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u := by
  obtain ⟨af, ag, ax, ac, am⟩ := a
  obtain ⟨bf, bg, bx, bc, bm⟩ := b
  exact ⟨bf.trans af, bg.trans ag, bx.trans ax, bc.trans ac, bm.trans am⟩

local macro "user_ambient_step" live:ident : tactic =>
  `(tactic| (
    have liveState := $live
    simp (config := { maxSteps := 25000 }) [Ambient, step, liveState, Cpu.stopped, wellFormed2,
      Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit,
      Oracle.draw, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset,
      Cpu.setRipChecked, Cpu.halt, Cpu.setMdPair, Cpu.mdHi, Discv5.ShellSend.X86_64.memoryOperand,
      Discv5.ShellSend.X86_64.leaOp, load, store, lea, signedByte, Mem.readSize, Mem.writeSize,
      Size.bytes, stringIter, repApplies, RepPrefix.terminates]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 25000 })
        [Ambient, Cpu.halt, Cpu.setRipChecked]) | rfl)
  ))

private theorem ambient_block0 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 0 ≤ i.val) (high : i.val < 10)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 0 ≤ n at low
  change n < 10 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block1 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 10 ≤ i.val) (high : i.val < 19)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 10 ≤ n at low
  change n < 19 at high
  have options : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block2 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 19 ≤ i.val) (high : i.val < 29)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 19 ≤ n at low
  change n < 29 at high
  have options : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block3 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 29 ≤ i.val) (high : i.val < 39)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 29 ≤ n at low
  change n < 39 at high
  have options : n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block4 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 39 ≤ i.val) (high : i.val < 49)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 39 ≤ n at low
  change n < 49 at high
  have options : n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block5 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 49 ≤ i.val) (high : i.val < 59)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 49 ≤ n at low
  change n < 59 at high
  have options : n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block6 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 59 ≤ i.val) (high : i.val < 69)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 59 ≤ n at low
  change n < 69 at high
  have options : n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block7 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 69 ≤ i.val) (high : i.val < 73)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 69 ≤ n at low
  change n < 73 at high
  have options : n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 := by omega
  rcases options with rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block8 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 73 ≤ i.val) (high : i.val < 74)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 73 ≤ n at low
  change n < 74 at high
  have options : n = 73 := by omega
  rcases options with rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block9 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 74 ≤ i.val) (high : i.val < 80)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 74 ≤ n at low
  change n < 80 at high
  have options : n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block10 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 80 ≤ i.val) (high : i.val < 89)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 80 ≤ n at low
  change n < 89 at high
  have options : n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

theorem user_ambient (i : Slot) (s : Cpu) (instr : Instr)
    (code : decode (bytesAt i) = some (.user instr)) (live : s.ms = none) :
    Ambient s (step instr s) := by
  have imageEnd : i.val < 89 := i.isLt
  by_cases bound0 : i.val < 10
  · exact ambient_block0 i s instr (by omega) bound0 code live
  by_cases bound1 : i.val < 19
  · exact ambient_block1 i s instr (by omega) bound1 code live
  by_cases bound2 : i.val < 29
  · exact ambient_block2 i s instr (by omega) bound2 code live
  by_cases bound3 : i.val < 39
  · exact ambient_block3 i s instr (by omega) bound3 code live
  by_cases bound4 : i.val < 49
  · exact ambient_block4 i s instr (by omega) bound4 code live
  by_cases bound5 : i.val < 59
  · exact ambient_block5 i s instr (by omega) bound5 code live
  by_cases bound6 : i.val < 69
  · exact ambient_block6 i s instr (by omega) bound6 code live
  by_cases bound7 : i.val < 73
  · exact ambient_block7 i s instr (by omega) bound7 code live
  by_cases bound8 : i.val < 74
  · exact ambient_block8 i s instr (by omega) bound8 code live
  by_cases bound9 : i.val < 80
  · exact ambient_block9 i s instr (by omega) bound9 code live
  exact ambient_block10 i s instr (by omega) imageEnd code live

theorem endpoint_instruction_ambient (s : Cpu) (live : s.ms = none)
    (instr : Instr) (bytes : List UInt8)
    (decoded : Discv5.ShellEndpoint.X86_64.decode bytes = some instr) :
    Ambient s (step instr s) := by
  unfold Discv5.ShellEndpoint.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    simp [Ambient, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellEndpoint.X86_64.compareFamily, Discv5.ShellSockaddr.X86_64.branch,
      Discv5.ShellEndpoint.X86_64.mergePrefix, Discv5.ShellSockaddr.X86_64.setLength]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked]) | rfl)

  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all

theorem endpoint_ambient {s t : Cpu} {base stop trace}
    (run : Discv5.ShellEndpoint.X86_64.Completed .linux base stop s trace t) : Ambient s t := by
  induction run with
  | returned => exact .refl _
  | @next s final instr tail live away fetched suffix ih =>
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact (endpoint_instruction_ambient s live instr _ fetched).trans ih
    · cases fetched

theorem Replay.ambient {base stop s t trace effects}
    (run : Replay base stop originalSP s trace effects t) : Ambient s t := by
  induction run with
  | done => exact .refl _
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    rw [bytes] at decoded
    exact (retired ▸ user_ambient i _ instr decoded live).trans ih
  | clock completion pc running link stack completed tail ih =>
    exact (show Ambient _ _ from completed.1.untouched.2.2).trans ih
  | endpoint pc running link stack completed tail ih =>
    exact (endpoint_ambient completed).trans ih
  | poll completion live running pc bytes number tail ih =>
    exact (show Ambient _ _ from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans ih
  | recv completion live running pc bytes number tail ih =>
    exact (show Ambient _ _ from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans ih

end Discv5.ShellReceive.X86_64.Linux
