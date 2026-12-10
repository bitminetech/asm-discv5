import Proofs.Discv5ShellClockX86_64WindowsSaved
import Proofs.Discv5ShellClockX86_64WindowsRandomMemory

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.Bucket.X86_64 (spillAddress spillRegister writeN_outside read_word_unchanged)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem home_saved_apart {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) {i j k : Nat} (hi : i < 32) (hj : j < 8) (hk : k < 6) :
    s.regs.rsp - 96#64 + 8#64 + BitVec.ofNat 64 i ≠ spillAddress s (k+1) + BitVec.ofNat 64 j := by
  have homeBase : s.regs.rsp - 96#64 + 8#64 = spillAddress s 11 := by
    simp [spillAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [homeBase]
  intro eq
  have num := congrArg BitVec.toNat eq
  have n11 := slot_nat entry (n := 11) (by decide)
  have nk := slot_nat entry (n := k+1) (by omega)
  have lower := entry.stackRoom
  have upper := s.regs.rsp.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, n11, nk,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * 11 + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * (k+1) + j < 2^64 by omega)] at num
  omega

theorem returned_saved_byte {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) {k j : Nat} (hk : k < 6) (hj : j < 8) :
    (returned rngAPI random s t).mem.read (spillAddress s (k+1) + BitVec.ofNat 64 j) =
      t.mem.read (spillAddress s (k+1) + BitVec.ofNat 64 j) := by
  let a := spillAddress s (k+1) + BitVec.ofNat 64 j
  have inside : (frame s.regs.rsp).Contains a := slot_inside entry (by omega) (by omega) hj
  have outsideTick : ¬ (tick s).Contains a := fun h => entry.tickFrameApart a h inside
  have dest : (ready rngAPI s t).regs.rdx = output s + 8#64 := by
    simpa [ready, called, Cpu.setRip, Cpu.push, CallPermitted] using (called_permitted s t live).2.1
  have sp : (ready rngAPI s t).regs.rsp = s.regs.rsp - 96#64 := by
    simp [ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops,
      Cpu.setReg, Cpu.setRip, Cpu.push, Regs.set, Regs.get, Value.writeView, stack, BitVec.sub_sub]
  change (random.writeEntropy (ready rngAPI s t).regs.rdx
    (random.writeHome (ready rngAPI s t).regs.rsp (ready rngAPI s t).mem)).read a = t.mem.read a
  rw [dest, sp, entropy_outside, home_outside]
  · change ((argFlags s t).mem.writeSize .q ((argFlags s t).regs.rsp - 8#64) (s.rip + 58#64)).read a = _
    have asp : (argFlags s t).regs.rsp = t.regs.rsp := by
      simp [argFlags, argLength, argPointer, zeroHandle, stored, afterNops, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
    rw [asp, stack]
    have addr : s.regs.rsp - 88#64 - 8#64 = spillAddress s 12 := by simp [spillAddress, BitVec.sub_sub]
    rw [addr, (setup_facts s t live).2.2.2.2.2.2.2.1]
    change ((t.mem.writeSize .q (output s) t.regs.rax).writeSize .q _ _).read a = _
    unfold Mem.writeSize
    rw [writeN_outside, writeN_outside]
    · intro i hi eq
      exact outsideTick (eq ▸ region_offset _ (entry.valid (tick s) (by simp)) i (by change i < 8 at hi; change i < 40; omega))
    · intro i hi eq
      change spillAddress s (k+1) + BitVec.ofNat 64 j = spillAddress s 12 + BitVec.ofNat 64 i at eq
      exact (slots_separate entry (i := 12) (k := k+1) (by decide) (by omega) (by decide) (by omega) (by omega) i hi j hj) eq.symm
  · intro i hi
    exact home_saved_apart entry hi hj hk
  · intro i hi eq
    exact outsideTick (eq ▸ tick_entropy_inside entry i hi)

theorem returned_rng_saved_word {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) {k : Nat} (hk : k < 6) :
    (returned rngAPI random s t).mem.readSize .q (spillAddress s (k+1)) =
      t.mem.readSize .q (spillAddress s (k+1)) := by
  apply read_word_unchanged
  intro j hj
  exact returned_saved_byte entry random live stack hk hj

theorem child_return_memory {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {clock : Discv5.ShellNow.X86_64.Windows.Completion}
    {events : List Discv5.ShellNow.X86_64.Windows.Observation} (entry : Entry g clockAPI rngAPI s)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    (finished : Discv5.ShellNow.X86_64.Windows.Finished clockAPI clock (childEntry s) t events) :
    t.mem.readSize .q s.regs.rsp = continuation s := by
  unfold continuation
  apply read_word_unchanged
  intro i fit
  have inside : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 i) := by
    apply region_offset _ (entry.valid (returnSlot s.regs.rsp) (by simp))
    exact fit
  exact (child_preserved entry clock checked finished).2.2.2.2.2.2 _
    (entry.returnApart (childFrame s.regs.rsp) (by simp) _ inside)
    (entry.returnApart (frame s.regs.rsp) (by simp) _ inside)

theorem rng_return_memory {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {clock : Discv5.ShellNow.X86_64.Windows.Completion}
    {events : List Discv5.ShellNow.X86_64.Windows.Observation} (entry : Entry g clockAPI rngAPI s)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    (finished : Discv5.ShellNow.X86_64.Windows.Finished clockAPI clock (childEntry s) t events)
    (random : RandomCompletion) :
    (returned rngAPI random s t).mem.readSize .q s.regs.rsp = continuation s := by
  have facts := child_preserved entry clock checked finished
  rw [← child_return_memory entry checked finished]
  apply read_word_unchanged
  intro i fit
  have inside : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 i) := by
    apply region_offset _ (entry.valid (returnSlot s.regs.rsp) (by simp))
    exact fit
  exact returned_memory entry random facts.1 facts.2.2.1
    (entry.returnApart (frame s.regs.rsp) (by simp) _ inside)
    (entry.returnApart (tick s) (by simp) _ inside)

end Discv5.ShellClock.X86_64.Windows
