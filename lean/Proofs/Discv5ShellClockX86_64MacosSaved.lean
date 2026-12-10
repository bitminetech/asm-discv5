import Proofs.Discv5ShellClockX86_64MacosChild
import Proofs.Discv5BucketX86_64Saved

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills writeN_outside read_word_unchanged read_write_word)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem slot_nat {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) {n : Nat} (bound : n ≤ 8) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackRoom
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slots_separate {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) {i k : Nat}
    (one : 0 < i) (two : 0 < k) (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq equal
  have h := congrArg BitVec.toNat equal
  have natI := slot_nat entry first
  have natK := slot_nat entry second
  have stackFits := s.regs.rsp.isLt
  have stackLower := entry.stackRoom
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natI, natK, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

private theorem read_other_slot {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) (memory : Mem)
    (value : Val) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside memory _ _ value 8 (slots_separate entry one two first second distinct j hj)

theorem saved_word {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_slot entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem returned_saved_word {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) {i : Nat} (used : i < 6) :
    (callMemory s).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  unfold callMemory
  rw [read_other_slot entry _ _ (by omega) (by decide) (by omega) (by decide) (by omega)]
  exact saved_word entry 6 (by decide) used



theorem child_saved_word {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {clock : Discv5.ShellNow.X86_64.MacOS.Completion}
    {events : List Discv5.ShellNow.X86_64.MacOS.Observation} (entry : Entry g clockAPI rngAPI s)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements)
    (finished : Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock (childEntry s) t events)
    {i : Nat} (used : i < 6) :
    t.mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  have framed := (checked.memorySafety g clockAPI clock _ _ _ (child_entry entry) finished).2
  rw [← returned_saved_word entry used]
  apply read_word_unchanged
  intro j hj
  rw [← child_mem entry]
  apply framed
  intro inside
  have frame : (frame s.regs.rsp).Contains (spillAddress s (i + 1) + BitVec.ofNat 64 j) :=
    slot_inside entry (by omega) (by omega) hj
  exact entry.frameChildApart _ frame ((child_frame_eq entry) ▸ inside)

theorem child_return_memory {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    {clock : Discv5.ShellNow.X86_64.MacOS.Completion}
    {events : List Discv5.ShellNow.X86_64.MacOS.Observation} (entry : Entry g clockAPI rngAPI s)
    (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements)
    (finished : Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock (childEntry s) t events) :
    t.mem.readSize .q s.regs.rsp = continuation s := by
  unfold continuation
  apply read_word_unchanged
  intro i fit
  have inside : (returnSlot s.regs.rsp).Contains (s.regs.rsp + BitVec.ofNat 64 i) := by
    apply Discv5.ENREndpoint.X86_64.region_offset _ (entry.valid (returnSlot s.regs.rsp) (by simp))
    exact fit
  exact (child_preserved entry clock checked finished).2.2.2.2.2.2 _
    (entry.returnApart (childFrame s.regs.rsp) (by simp) _ inside)
    (entry.returnApart (frame s.regs.rsp) (by simp) _ inside)

end Discv5.ShellClock.X86_64.Macos
