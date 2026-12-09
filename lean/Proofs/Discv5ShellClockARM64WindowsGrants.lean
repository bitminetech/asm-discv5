import Proofs.Discv5ShellClockARM64WindowsABI

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem frame_access (s : State) {clockAPI rngAPI : Address} (entry : Entry clockAPI rngAPI s) (off width : Nat) (fits : off + width ≤ 64) :
    s.mem.canRead ((frame s).base + BitVec.ofNat 64 off) width = true ∧
    s.mem.canWrite ((frame s).base + BitVec.ofNat 64 off) width = true := by
  constructor
  · have all := entry.frameRead
    rw [show 64 = off + (width + (64 - (off + width))) by omega,
      Discv5.Copy.ARM64.canRead_split, Discv5.Copy.ARM64.canRead_split] at all
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1
  · have all := entry.frameWrite
    unfold Memory.canWrite at all ⊢
    rw [show 64 = off + (width + (64 - (off + width))) by omega,
      Discv5.Zero.ARM64.allPerm_split, Discv5.Zero.ARM64.allPerm_split] at all
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1

theorem timestamp_access (s : State) {clockAPI rngAPI : Address} (entry : Entry clockAPI rngAPI s) : s.mem.canWrite (destination s) 8 = true := by
  have all := entry.tickWrite
  unfold Memory.canWrite at all ⊢
  change s.mem.allPerm (fun p => p.w && !p.x) (destination s) 40 = true at all
  rw [show 40 = 8 + 32 by decide, Discv5.Zero.ARM64.allPerm_split] at all
  exact (Bool.and_eq_true_iff.mp all).1


set_option linter.unusedSimpArgs false in
theorem caller_access_granted (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (reply : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock reply t trace) :
    ∀ e ∈ trace.before ++ trace.after, AccessGranted s e := by
  rw [trace_all callee entry clock reply run]
  have executable (n : Nat) (inside : n < 23) : s.mem.canExec (sitePC s.pc n) 4 = true :=
    (entry.main ⟨n, inside⟩).2.1
  have p0 := frame_access s entry 0 16 (by omega)
  have p16 := frame_access s entry 16 16 (by omega)
  have p32 := frame_access s entry 32 16 (by omega)
  have p48 := frame_access s entry 48 16 (by omega)
  have tick := timestamp_access s entry
  have ex0 := executable 0 (by decide)
  have ex1 := executable 1 (by decide)
  have ex2 := executable 2 (by decide)
  have ex3 := executable 3 (by decide)
  have ex4 := executable 4 (by decide)
  have ex5 := executable 5 (by decide)
  have ex6 := executable 6 (by decide)
  have ex7 := executable 7 (by decide)
  have ex8 := executable 8 (by decide)
  have ex9 := executable 9 (by decide)
  have ex10 := executable 10 (by decide)
  have ex11 := executable 11 (by decide)
  have ex12 := executable 12 (by decide)
  have ex13 := executable 13 (by decide)
  have ex14 := executable 14 (by decide)
  have ex15 := executable 15 (by decide)
  have ex16 := executable 16 (by decide)
  have ex17 := executable 17 (by decide)
  have ex18 := executable 18 (by decide)
  have ex19 := executable 19 (by decide)
  have ex20 := executable 20 (by decide)
  have ex21 := executable 21 (by decide)
  have ex22 := executable 22 (by decide)
  have imp0 := (entry.rngThunk ⟨0, by decide⟩).2.1
  have imp1 := (entry.rngThunk ⟨1, by decide⟩).2.1
  have imp2 := (entry.rngThunk ⟨2, by decide⟩).2.1
  simp only [sitePC, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at ex0 ex1 ex2 ex3 ex4 ex5 ex6 ex7 ex8 ex9 ex10 ex11 ex12 ex13 ex14 ex15 ex16 ex17 ex18 ex19 ex20 ex21 ex22
  simp only [Discv5.ShellNow.ARM64.System.sitePC, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at imp0 imp1 imp2
  simp only [frame, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at p0 p16 p32 p48
  by_cases zero : reply.status = 0#32 <;>
    simp [canonicalTrace, canonicalImport, expectedRandom, zero, prefixTrace, setupTrace, saveTrace,
      statusTrace, returnTrace, AccessGranted, sitePC, frame, p0.1, p0.2, p16.1, p16.2,
      p32.1, p32.2, p48.1, p48.2, tick, entry.rngSlotRead, entry.rngExecutable, imp0, imp1, imp2, ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9, ex10, ex11, ex12, ex13, ex14, ex15, ex16, ex17, ex18, ex19, ex20, ex21, ex22]

theorem child_access_granted (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (reply : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock reply t trace) :
    ∀ e ∈ trace.clock, Discv5.ShellNow.ARM64.System.Granted .windows clockAPI (childEntry s) e := by
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry reply) pc (child_pc s)
    rw [← child_link s] at called
    exact (callee.memorySafety clockAPI clock (childEntry s) _ _ (checked_child_entry entry) called).1

end Discv5.ShellClock.ARM64.Windows
