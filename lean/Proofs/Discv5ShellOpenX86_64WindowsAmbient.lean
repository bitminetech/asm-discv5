import Proofs.Discv5ShellNowX86_64Windows
import Proofs.Discv5ShellOpenX86_64WindowsTraces

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows


open Discv5.ShellReceive.X86_64.Linux (signedByte load store lea Native)

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def Ambient (s t : Cpu) : Prop :=
  (∀ r : XmmReg, r ∈ [.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15] →
    t.xmm.get r = s.xmm.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

theorem Ambient.refl (s : Cpu) : Ambient s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨fun r hr => (b.1 r hr).trans (a.1 r hr), b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩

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
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 0 ≤ n at low
  change n < 10 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block1 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 10 ≤ i.val) (high : i.val < 20)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 10 ≤ n at low
  change n < 20 at high
  have options : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block2 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 20 ≤ i.val) (high : i.val < 30)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 20 ≤ n at low
  change n < 30 at high
  have options : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block3 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 30 ≤ i.val) (high : i.val < 40)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 30 ≤ n at low
  change n < 40 at high
  have options : n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block4 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 40 ≤ i.val) (high : i.val < 50)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 40 ≤ n at low
  change n < 50 at high
  have options : n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block5 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 50 ≤ i.val) (high : i.val < 60)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 50 ≤ n at low
  change n < 60 at high
  have options : n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block6 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 60 ≤ i.val) (high : i.val < 70)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 60 ≤ n at low
  change n < 70 at high
  have options : n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block7 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 70 ≤ i.val) (high : i.val < 80)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 70 ≤ n at low
  change n < 80 at high
  have options : n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block8 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 80 ≤ i.val) (high : i.val < 90)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 80 ≤ n at low
  change n < 90 at high
  have options : n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block9 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 90 ≤ i.val) (high : i.val < 100)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 90 ≤ n at low
  change n < 100 at high
  have options : n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block10 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 100 ≤ i.val) (high : i.val < 110)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 100 ≤ n at low
  change n < 110 at high
  have options : n = 100 ∨ n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

private theorem ambient_block11 (i : Slot) (s : Cpu) (instr : Instr)
    (low : 110 ≤ i.val) (high : i.val < 116)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  obtain ⟨n, bound⟩ := i
  change 110 ≤ n at low
  change n < 116 at high
  have options : n = 110 ∨ n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals user_ambient_step live

theorem user_ambient (i : Slot) (s : Cpu) (instr : Instr)
    (code : decode (bytesAt i) = some instr) (live : s.ms = none) :
    Ambient s (step instr s) := by
  have imageEnd : i.val < 116 := i.isLt
  by_cases bound0 : i.val < 10
  · exact ambient_block0 i s instr (by omega) bound0 code live
  by_cases bound1 : i.val < 20
  · exact ambient_block1 i s instr (by omega) bound1 code live
  by_cases bound2 : i.val < 30
  · exact ambient_block2 i s instr (by omega) bound2 code live
  by_cases bound3 : i.val < 40
  · exact ambient_block3 i s instr (by omega) bound3 code live
  by_cases bound4 : i.val < 50
  · exact ambient_block4 i s instr (by omega) bound4 code live
  by_cases bound5 : i.val < 60
  · exact ambient_block5 i s instr (by omega) bound5 code live
  by_cases bound6 : i.val < 70
  · exact ambient_block6 i s instr (by omega) bound6 code live
  by_cases bound7 : i.val < 80
  · exact ambient_block7 i s instr (by omega) bound7 code live
  by_cases bound8 : i.val < 90
  · exact ambient_block8 i s instr (by omega) bound8 code live
  by_cases bound9 : i.val < 100
  · exact ambient_block9 i s instr (by omega) bound9 code live
  by_cases bound10 : i.val < 110
  · exact ambient_block10 i s instr (by omega) bound10 code live
  exact ambient_block11 i s instr (by omega) imageEnd code live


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
    (run : Discv5.ShellEndpoint.X86_64.Completed .windows base stop s trace t) : Ambient s t := by
  induction run with
  | returned => exact .refl _
  | @next s final instr tail live away fetched suffix ih =>
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact (endpoint_instruction_ambient s live instr _ fetched).trans ih
    · cases fetched

theorem sockaddr_instruction_ambient (s : Cpu) (live : s.ms = none)
    (instr : Instr) (bytes : List UInt8)
    (decoded : Discv5.ShellSockaddr.X86_64.decode bytes = some instr) :
    Ambient s (step instr s) := by
  unfold Discv5.ShellSockaddr.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    simp [Ambient, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellSockaddr.X86_64.cmp, Discv5.ShellSockaddr.X86_64.branch,
      Discv5.ShellSockaddr.X86_64.setLength]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked]) | rfl)

  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all

theorem sockaddr_ambient {s t : Cpu} {base stop trace}
    (run : Discv5.ShellSockaddr.X86_64.Completed .windows base stop s trace t) : Ambient s t := by
  induction run with
  | returned => exact .refl _
  | @next s final instr tail live away fetched suffix ih =>
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · exact (sockaddr_instruction_ambient s live instr _ fetched).trans ih
    · cases fetched

theorem thunk_ambient (delta : Val) (s : Cpu) (live : s.ms = none) :
    Ambient s (step (importInstruction delta) s) := by
  unfold importInstruction
  user_ambient_step live

theorem Runs.ambient {c flags origin old last s t trace effects}
    (run : Runs c flags origin s trace effects t old last) : Ambient s t := by
  induction run with
  | done => exact .refl _
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    rw [bytes] at decoded
    exact (retired ▸ user_ambient i _ instr decoded live).trans ih
  | sockaddr pc running link stack completed tail ih =>
    exact (sockaddr_ambient completed).trans ih
  | endpoint pc running link stack completed tail ih =>
    exact (endpoint_ambient completed).trans ih
  | thunk op live running pc bytes decoded retired tail ih =>
    exact (retired ▸ thunk_ambient _ _ live).trans ih
  | @native s u tr effects old last op live running pc stack license tail ih =>
    have same : Ambient s (resume c flags op old s) :=
      (Discv5.ShellNow.X86_64.Windows.completion_untouched (flags op) s).2
    exact same.trans ih

end Discv5.ShellOpen.X86_64.Windows
