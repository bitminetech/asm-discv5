import Proofs.Discv5ShellReceiveX86_64LinuxAccess
import Proofs.Discv5ShellReceiveX86_64LinuxFetch

namespace Discv5.ShellReceive.X86_64.Linux

open X86

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def paddingSlot : Slot := ⟨73, by decide⟩
def paddingInstruction : Instr := ⟨.repstrop .rep .stos .b, 2⟩

def advancePadding (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rdi := s.regs.rdi + 1, rcx := s.regs.rcx - 1}
    mem := s.mem.write s.regs.rdi 0}

private theorem stos_applies : repApplies .rep .stos = true := by decide

theorem padding_zero {s : Cpu} (live : s.ms = none) (count : s.regs.rcx = 0) :
    step paddingInstruction s = s.setRip (s.rip + 2) := by
  simp [paddingInstruction, step, Cpu.stopped, live, stos_applies, Regs.get, count]

theorem padding_nonzero {s : Cpu} (live : s.ms = none) (forward : s.flags.df = false)
    (byte : s.regs.rax = 0) (count : s.regs.rcx ≠ 0) :
    step paddingInstruction s = advancePadding s := by
  change s.regs.rcx ≠ 0#64 at count
  simp [paddingInstruction, step, Cpu.stopped, live, stos_applies, Regs.get, count,
    stringIter, Cpu.getReg, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Mem.writeSize, Mem.writeN,
    Value.trunc, Size.mask, Value.writeView, RepPrefix.terminates, forward, byte,
    Regs.set, advancePadding]

def zeroBytes (m : Mem) (start : Val) : Nat → Mem
  | 0 => m
  | n + 1 => zeroBytes (m.write start 0) (start + 1) n

def PaddingRegion (original s : Cpu) (n : Nat) : Prop :=
  ∀ j < n, Writes original (s.regs.rdi + BitVec.ofNat 64 j)

theorem padding_next_frame {original s : Cpu} (stable : Frame original s)
    (allowed : Writes original s.regs.rdi) : Frame original (advancePadding s) := by
  intro a outside
  have apart : a ≠ s.regs.rdi := by
    intro same
    exact outside (same.symm ▸ allowed)
  rw [show (advancePadding s).mem = s.mem.write s.regs.rdi 0 from rfl,
    Mem.read_write_ne _ _ _ _ apart]
  exact stable a outside

structure PaddingExit (initial finished : Cpu) (n : Nat) : Prop where
  memory : finished.mem = zeroBytes initial.mem initial.regs.rdi n
  pc : finished.rip = initial.rip + 2
  cursor : finished.regs.rdi = initial.regs.rdi + BitVec.ofNat 64 n
  count : finished.regs.rcx = 0
  otherRegs : ∀ r : GPR, r ≠ .rdi → r ≠ .rcx → finished.regs.get r = initial.regs.get r
  live : finished.ms = initial.ms
  flags : finished.flags = initial.flags
  df : finished.flags.df = false

theorem pad_run {g table socket deadline original s} (entry : Entry g table socket deadline original)
    (n : Nat) (bounded : n ≤ 7)
    (live : s.ms = none) (pc : s.rip = pcAt original.rip paddingSlot)
    (stable : Frame original s) (allowed : PaddingRegion original s n)
    (count : s.regs.rcx = BitVec.ofNat 64 n)
    (forward : s.flags.df = false) (byte : s.regs.rax = 0) :
    ∃ finished trace, Replay original.rip (continuation original) original.regs.rsp s trace [] finished ∧
      trace.length = n + 1 ∧ PaddingExit s finished n ∧ TraceWithin original trace := by
  induction n generalizing s with
  | zero =>
    refine ⟨s.setRip (s.rip + 2), [.user (observe s paddingInstruction)], ?_, rfl, ?_, ?_⟩
    · exact ordinary_step entry paddingSlot paddingInstruction rfl live stable pc (padding_zero live count)
    · exact ⟨rfl, rfl, by simp [Cpu.setRip], count, fun _ _ _ => rfl, rfl, rfl, forward⟩
    · apply TraceWithin.single
      exact ⟨parent_fetch_within (length := 2) entry pc (by decide),
        AccessWithin.noData rfl (by simp [observe, paddingInstruction, count])⟩
  | succ n ih =>
    have nPos : s.regs.rcx ≠ 0 := by
      rw [count]
      intro z
      have num := congrArg BitVec.toNat z
      change (n + 1) % 2^64 = 0 at num
      rw [Nat.mod_eq_of_lt (by omega)] at num
      omega
    have now : Writes original s.regs.rdi := by
      simpa using allowed 0 (by omega)
    let next := advancePadding s
    have more : PaddingRegion original next n := by
      intro j fit
      change Writes original (s.regs.rdi + 1#64 + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact allowed (1 + j) (by omega)
    have nextCount : next.regs.rcx = BitVec.ofNat 64 n := by
      change s.regs.rcx - 1 = _
      rw [count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨finished, trace, tail, len, exit, inside⟩ :=
      ih (s := next) (by omega) live pc (padding_next_frame stable now) more nextCount forward byte
    have head := ordinary_step entry paddingSlot paddingInstruction rfl live stable pc
      (padding_nonzero live forward byte nPos)
    refine ⟨finished, .user (observe s paddingInstruction) :: trace, head.append tail, ?_, ?_, ?_⟩
    · simp only [List.length_cons, len]
    · obtain ⟨mem, returned, ptr, done, same, stopped, flags, df⟩ := exit
      refine ⟨mem, returned, ?_, done, ?_, stopped, flags, df⟩
      · rw [ptr]
        change s.regs.rdi + 1#64 + BitVec.ofNat 64 n = _
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        congr 2
        omega
      · intro r notPointer notCount
        rw [same r notPointer notCount]
        cases r <;> simp_all [next, advancePadding, Regs.get]
    · apply (TraceWithin.single ?_).append inside
      refine ⟨parent_fetch_within (length := 2) entry pc (by decide),
        AccessWithin.writeOnly (p := s.regs.rdi) (n := 1) rfl (by change (if s.regs.rcx = 0 then none else some (s.regs.rdi,1)) = _; rw [if_neg nPos]) ?_⟩
      intro i fit
      have zero : i = 0 := by omega
      subst i
      simpa using now

end Discv5.ShellReceive.X86_64.Linux
