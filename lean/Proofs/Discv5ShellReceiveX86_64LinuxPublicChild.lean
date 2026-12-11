import Proofs.Discv5ShellReceiveX86_64LinuxPublicMemory

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem erase_endpoint_instruction (s : Cpu) (instr : Instr) (hidden : Val → Bool) (alternate : Mem)
    (same : eraseMemory hidden alternate = eraseMemory hidden s.mem) (bs : List UInt8)
    (decoded : Discv5.ShellEndpoint.X86_64.decode bs = some instr) (live : s.ms = none)
    (rd : ReadVisible hidden (Discv5.ShellEndpoint.X86_64.observe s instr)) :
    Discv5.ShellEndpoint.X86_64.observe {s with mem := alternate} instr = Discv5.ShellEndpoint.X86_64.observe s instr ∧
    erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  unfold Discv5.ShellEndpoint.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (Discv5.ShellEndpoint.X86_64.observe s _).read = some (p,k)) :
        alternate.readN p k = s.mem.readN p k :=
      eraseMemory_readN _ _ _ same p k (rd p k eq)
    have write (p : Val) (v : Val) (width : Nat) :
        eraseMemory hidden (alternate.writeN p v width) = eraseMemory hidden (s.mem.writeN p v width) :=
      eraseMemory_writeN _ _ _ same p v width
    simp [Discv5.ShellEndpoint.X86_64.observe, Discv5.ShellSockaddr.X86_64.observe,
      Discv5.ShellSockaddr.X86_64.memory, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read
    simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellEndpoint.X86_64.compareFamily, Discv5.ShellEndpoint.X86_64.mergePrefix,
      Discv5.ShellSockaddr.X86_64.branch, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.setLength, erase,
      Mem.readSize, Mem.writeSize, Size.bytes, read, write, same]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, erase]) | rfl)
  by_cases branch : Cc.ne.eval s.flags <;> simp [branch, same]
  all_goals split <;> simp_all

local macro "erase_clock_user_finish" s:ident hidden:ident alternate:ident same:ident rd:ident live:ident image:ident : tactic =>
  `(tactic| (
    all_goals
      have imageProof := $image
      cases imageProof
    all_goals
      let cpu := $s
      let redacted := $hidden
      let replaced := $alternate
      have memoryEq := $same
      have granted := $rd
      have running := $live
      refine ⟨rfl, ?_⟩
      have read (p k) (eq : (Discv5.ShellNow.X86_64.Linux.userEvent cpu _).read = some (p,k)) :
          replaced.readN p k = cpu.mem.readN p k :=
        eraseMemory_readN _ _ _ memoryEq p k (granted p k eq)
      dsimp only [cpu, replaced] at read
      simp [Discv5.ShellNow.X86_64.Linux.userEvent] at read
      simp [step, running, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
        Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
        Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
        Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt, Cpu.setMdPair, Cpu.mdHi,
        erase, Mem.readSize, Mem.writeSize, Size.bytes, read, memoryEq]
      <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, erase]) | rfl)
  ))

private theorem erase_clock_user_block0 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) (lo : 0 ≤ i.val) (hi : i.val < 4) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  erase_clock_user_finish s hidden alternate same rd live image

private theorem erase_clock_user_block1 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) (lo : 4 ≤ i.val) (hi : i.val < 9) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl
  erase_clock_user_finish s hidden alternate same rd live image

private theorem erase_clock_user_block2 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) (lo : 9 ≤ i.val) (hi : i.val < 10) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 9 := by omega
  rcases choices with rfl
  erase_clock_user_finish s hidden alternate same rd live image

private theorem erase_clock_user_block3 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) (lo : 10 ≤ i.val) (hi : i.val < 12) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 10 ∨ n = 11 := by omega
  rcases choices with rfl | rfl
  erase_clock_user_finish s hidden alternate same rd live image

-- Keep the immediate polymorphic so replay never reduces the literal
-- through the implementation of 32-bit register writes.
private theorem erase_clock_user_immediate (s : Cpu) (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (value : Val) (live : s.ms = none) :
    erase hidden (step ⟨.mov .d (.reg .r8) (.imm value), 6⟩ {s with mem := alternate}) =
      erase hidden (step ⟨.mov .d (.reg .r8) (.imm value), 6⟩ s) := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Value.writeView, erase, same]

private theorem erase_clock_user_block4 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) (lo : 12 ≤ i.val) (hi : i.val < 13) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 12 := by omega
  rcases choices with rfl
  cases image
  exact ⟨rfl, erase_clock_user_immediate s hidden alternate same 1000000 live⟩

private theorem erase_clock_user_block5 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) (lo : 13 ≤ i.val) (hi : i.val < 17) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  erase_clock_user_finish s hidden alternate same rd live image

theorem erase_clock_user (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (hidden : Val → Bool) (alternate : Mem) (same : eraseMemory hidden alternate = eraseMemory hidden s.mem)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, hidden (p + BitVec.ofNat 64 j) = false) :
    Discv5.ShellNow.X86_64.Linux.userEvent {s with mem := alternate} i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      erase hidden (step instr {s with mem := alternate}) = erase hidden (step instr s) := by
  have top := i.isLt
  by_cases block0 : i.val < 4
  · exact erase_clock_user_block0 i s instr hidden alternate same image live rd (by omega) block0
  by_cases block1 : i.val < 9
  · exact erase_clock_user_block1 i s instr hidden alternate same image live rd (by omega) block1
  by_cases block2 : i.val < 10
  · exact erase_clock_user_block2 i s instr hidden alternate same image live rd (by omega) block2
  by_cases block3 : i.val < 12
  · exact erase_clock_user_block3 i s instr hidden alternate same image live rd (by omega) block3
  by_cases block4 : i.val < 13
  · exact erase_clock_user_block4 i s instr hidden alternate same image live rd (by omega) block4
  exact erase_clock_user_block5 i s instr hidden alternate same image live rd (by omega) (by omega)

end Discv5.ShellReceive.X86_64.Linux
