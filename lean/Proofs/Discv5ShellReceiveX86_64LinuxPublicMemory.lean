import Proofs.Discv5ShellReceiveX86_64LinuxCommute

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

/-- Datagram payload bytes and the caller’s preexisting output bytes are private to
the caller. The architectural public trace carries their addresses and sizes. -/
def eraseMemory (hidden : Val → Bool) (m : Mem) : Mem :=
  ⟨m.bytes.filter (fun cell => !hidden cell.1)⟩

def erase (hidden : Val → Bool) (s : Cpu) : Cpu :=
  {s with mem := eraseMemory hidden s.mem}

theorem eraseMemory_read (hidden : Val → Bool) (m : Mem) (a : Val)
    (visible : hidden a = false) : (eraseMemory hidden m).read a = m.read a := by
  obtain ⟨cells⟩ := m
  induction cells with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨p, value⟩ := entry
    by_cases matchAddr : p = a
    · subst p
      simp [eraseMemory, Mem.read, visible]
    · cases quiet : hidden p <;> simpa [eraseMemory, Mem.read, quiet, matchAddr] using ih

theorem eraseMemory_readN (hidden : Val → Bool) (m n : Mem) (same : eraseMemory hidden m = eraseMemory hidden n)
    (p : Val) (width : Nat) (visible : ∀ j < width, hidden (p + BitVec.ofNat 64 j) = false) :
    m.readN p width = n.readN p width := by
  apply Mem.readN_congr
  intro j fit
  rw [← eraseMemory_read hidden m _ (visible j fit), ← eraseMemory_read hidden n _ (visible j fit), same]

theorem eraseMemory_write (hidden : Val → Bool) (m n : Mem)
    (same : eraseMemory hidden m = eraseMemory hidden n) (p : Val) (v : BitVec 8) :
    eraseMemory hidden (m.write p v) = eraseMemory hidden (n.write p v) := by
  cases quiet : hidden p
  · simpa [eraseMemory, Mem.write, quiet] using congrArg (fun mem : Mem => mem.write p v) same
  · simpa [eraseMemory, Mem.write, quiet] using same

theorem eraseMemory_writeN (hidden : Val → Bool) (m n : Mem)
    (same : eraseMemory hidden m = eraseMemory hidden n) (p v : Val) (width : Nat) :
    eraseMemory hidden (m.writeN p v width) = eraseMemory hidden (n.writeN p v width) := by
  induction width generalizing m n p v with
  | zero => exact same
  | succ width ih =>
    exact ih _ _ (eraseMemory_write hidden _ _ same p _) (p+1) (v >>> 8)

theorem eraseMemory_hidden_write (hidden : Val → Bool) (m : Mem) (p : Val) (v : BitVec 8)
    (hiddenByte : hidden p = true) :
    eraseMemory hidden (m.write p v) = eraseMemory hidden m := by
  simp [eraseMemory, Mem.write, hiddenByte]

def ReadVisible (hidden : Val → Bool) (access : Discv5.Action.X86_64.Access) : Prop :=
  ∀ p n, access.read = some (p, n) → ∀ i < n, hidden (p + BitVec.ofNat 64 i) = false

theorem erase_eq_nonmemory {h : Val → Bool} {s u : Cpu} (same : erase h s = erase h u) :
    u = {s with mem := u.mem} := by
  have h := congrArg (fun c : Cpu => {c with mem := u.mem}) same
  exact h.symm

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
    simp [observe, Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp,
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

private theorem erase_block0 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 0 ≤ i.val) (high : i.val < 10)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 0 ≤ n at low
  change n < 10 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block1 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 10 ≤ i.val) (high : i.val < 19)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 10 ≤ n at low
  change n < 19 at high
  have options : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block2 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 19 ≤ i.val) (high : i.val < 29)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 19 ≤ n at low
  change n < 29 at high
  have options : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
      n = 27 ∨ n = 28 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block3 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 29 ≤ i.val) (high : i.val < 39)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 29 ≤ n at low
  change n < 39 at high
  have options : n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨
      n = 37 ∨ n = 38 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block4 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 39 ≤ i.val) (high : i.val < 49)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 39 ≤ n at low
  change n < 49 at high
  have options : n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨
      n = 47 ∨ n = 48 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block5 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 49 ≤ i.val) (high : i.val < 59)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 49 ≤ n at low
  change n < 59 at high
  have options : n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨
      n = 57 ∨ n = 58 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block6 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 59 ≤ i.val) (high : i.val < 69)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 59 ≤ n at low
  change n < 69 at high
  have options : n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨
      n = 67 ∨ n = 68 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block7 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 69 ≤ i.val) (high : i.val < 73)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 69 ≤ n at low
  change n < 73 at high
  have options : n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 := by omega
  rcases options with rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block8 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 73 ≤ i.val) (high : i.val < 74)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 73 ≤ n at low
  change n < 74 at high
  have options : n = 73 := by omega
  rcases options with rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block9 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 74 ≤ i.val) (high : i.val < 80)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 74 ≤ n at low
  change n < 80 at high
  have options : n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live

private theorem erase_block10 (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (low : 80 ≤ i.val) (high : i.val < 89)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  obtain ⟨n, bound⟩ := i
  change 80 ≤ n at low
  change n < 89 at high
  have options : n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨
      n = 88 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals erase_native_step u hidden alternate same rd live



theorem erase_user (i : Slot) (u : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden u.mem)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadVisible hidden (observe u instr)) :
    observe {u with mem := alternate} instr = observe u instr ∧
      erase hidden (step instr {u with mem := alternate}) = erase hidden (step instr u) := by
  have imageEnd : i.val < 89 := i.isLt
  by_cases bound0 : i.val < 10
  · exact erase_block0 i u instr hidden alternate same (by omega) bound0 code live rd
  by_cases bound1 : i.val < 19
  · exact erase_block1 i u instr hidden alternate same (by omega) bound1 code live rd
  by_cases bound2 : i.val < 29
  · exact erase_block2 i u instr hidden alternate same (by omega) bound2 code live rd
  by_cases bound3 : i.val < 39
  · exact erase_block3 i u instr hidden alternate same (by omega) bound3 code live rd
  by_cases bound4 : i.val < 49
  · exact erase_block4 i u instr hidden alternate same (by omega) bound4 code live rd
  by_cases bound5 : i.val < 59
  · exact erase_block5 i u instr hidden alternate same (by omega) bound5 code live rd
  by_cases bound6 : i.val < 69
  · exact erase_block6 i u instr hidden alternate same (by omega) bound6 code live rd
  by_cases bound7 : i.val < 73
  · exact erase_block7 i u instr hidden alternate same (by omega) bound7 code live rd
  by_cases bound8 : i.val < 74
  · exact erase_block8 i u instr hidden alternate same (by omega) bound8 code live rd
  by_cases bound9 : i.val < 80
  · exact erase_block9 i u instr hidden alternate same (by omega) bound9 code live rd
  exact erase_block10 i u instr hidden alternate same (by omega) imageEnd code live rd



end Discv5.ShellReceive.X86_64.Linux
