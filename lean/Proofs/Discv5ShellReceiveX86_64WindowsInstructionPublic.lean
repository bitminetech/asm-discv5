import Proofs.Discv5ShellReceiveX86_64WindowsCommute
import Proofs.Discv5ShellReceiveX86_64LinuxPublicMemory

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.X86_64.Linux
  (erase eraseMemory ReadVisible eraseMemory_readN eraseMemory_writeN eraseMemory_write load store lea signedByte)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

local macro "erase_native_step" u:ident hidden:ident alternate:ident same:ident rd:ident live:ident : tactic =>
  `(tactic| (
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (observe $u _).read = some (p,k)) :
        ($alternate).readN p k = ($u).mem.readN p k :=
      eraseMemory_readN _ _ _ $same p k ($rd p k eq)
    have write (p : Val) (v : Val) (n : Nat) :
        eraseMemory $hidden (($alternate).writeN p v n) = eraseMemory $hidden (($u).mem.writeN p v n) :=
      eraseMemory_writeN _ _ _ $same p v n
    have liveState := $live
    have sameMem := $same
    simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp,
      load, store, lea, signedByte, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read
    simp (config := { maxSteps := 25000 }) [step, liveState, Cpu.stopped, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked,
      Cpu.halt, Cpu.setMdPair, Cpu.mdHi, Discv5.ShellSend.X86_64.memoryOperand,
      Discv5.ShellSend.X86_64.leaOp, load, store, lea, signedByte, erase,
      Mem.readSize, Mem.writeSize, Size.bytes, stringIter, repApplies, RepPrefix.terminates,
      read, write, sameMem, eraseMemory_write _ _ _ sameMem]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 25000 })
      [Cpu.halt, Cpu.setRipChecked, erase, eraseMemory_write _ _ _ sameMem]) | rfl)
  ))

private theorem public_slots_0 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 0 ≤ slot.val) (high : slot.val < 8)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 0 ≤ n at low
  change n < 8 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_8 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 8 ≤ slot.val) (high : slot.val < 16)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 8 ≤ n at low
  change n < 16 at high
  have options : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_16 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 16 ≤ slot.val) (high : slot.val < 24)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 16 ≤ n at low
  change n < 24 at high
  have options : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_24 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 24 ≤ slot.val) (high : slot.val < 32)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 24 ≤ n at low
  change n < 32 at high
  have options : n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_32 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 32 ≤ slot.val) (high : slot.val < 40)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 32 ≤ n at low
  change n < 40 at high
  have options : n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_40 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 40 ≤ slot.val) (high : slot.val < 48)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 40 ≤ n at low
  change n < 48 at high
  have options : n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_48 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 48 ≤ slot.val) (high : slot.val < 56)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 48 ≤ n at low
  change n < 56 at high
  have options : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_56 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 56 ≤ slot.val) (high : slot.val < 64)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 56 ≤ n at low
  change n < 64 at high
  have options : n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_64 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 64 ≤ slot.val) (high : slot.val < 72)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 64 ≤ n at low
  change n < 72 at high
  have options : n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_72 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 72 ≤ slot.val) (high : slot.val < 80)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 72 ≤ n at low
  change n < 80 at high
  have options : n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

private theorem public_slots_80 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (low : 80 ≤ slot.val) (high : slot.val < 82)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, fits⟩ := slot
  change 80 ≤ n at low
  change n < 82 at high
  have options : n = 80 ∨ n = 81 := by omega
  rcases options with rfl | rfl
  all_goals cases decoded
  all_goals erase_native_step s hidden alternate same rd live

theorem instruction_public (site : Site) (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (decoded : decode site.encoding = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (observe s instr)) :
    observe {s with mem := alternate} instr = observe s instr ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  cases site with
  | wrapper slot =>
    by_cases bound0 : slot.val < 8
    · exact public_slots_0 slot s instr hidden alternate same (by omega) bound0 decoded live rd
    by_cases bound8 : slot.val < 16
    · exact public_slots_8 slot s instr hidden alternate same (by omega) bound8 decoded live rd
    by_cases bound16 : slot.val < 24
    · exact public_slots_16 slot s instr hidden alternate same (by omega) bound16 decoded live rd
    by_cases bound24 : slot.val < 32
    · exact public_slots_24 slot s instr hidden alternate same (by omega) bound24 decoded live rd
    by_cases bound32 : slot.val < 40
    · exact public_slots_32 slot s instr hidden alternate same (by omega) bound32 decoded live rd
    by_cases bound40 : slot.val < 48
    · exact public_slots_40 slot s instr hidden alternate same (by omega) bound40 decoded live rd
    by_cases bound48 : slot.val < 56
    · exact public_slots_48 slot s instr hidden alternate same (by omega) bound48 decoded live rd
    by_cases bound56 : slot.val < 64
    · exact public_slots_56 slot s instr hidden alternate same (by omega) bound56 decoded live rd
    by_cases bound64 : slot.val < 72
    · exact public_slots_64 slot s instr hidden alternate same (by omega) bound64 decoded live rd
    by_cases bound72 : slot.val < 80
    · exact public_slots_72 slot s instr hidden alternate same (by omega) bound72 decoded live rd
    exact public_slots_80 slot s instr hidden alternate same (by omega) slot.isLt decoded live rd
  | pollThunk | receiveThunk | errorThunk =>
    cases decoded
    all_goals erase_native_step s hidden alternate same rd live

end Discv5.ShellReceive.X86_64.Windows
