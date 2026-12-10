import Proofs.Discv5ShellClockARM64MacosSaved
namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline

def prefixTrace (s : State) : List Observation :=
  setupTrace s ++ [⟨sitePC s.pc 5, none, none, none⟩, ⟨sitePC s.pc 6, none, none, none⟩,
    ⟨sitePC s.pc 7, none, none, none⟩]

def zeroTrace (s : State) : List Observation :=
  [⟨sitePC s.pc 8, none, none, none⟩,
   ⟨sitePC s.pc 15, none, none, none⟩,
   ⟨sitePC s.pc 16, some ((frame s).base + 48, 16), none, none⟩,
   ⟨sitePC s.pc 17, some ((frame s).base + 32, 16), none, none⟩,
   ⟨sitePC s.pc 18, some ((frame s).base + 16, 16), none, none⟩,
   ⟨sitePC s.pc 19, some ((frame s).base, 16), none, none⟩,
   ⟨sitePC s.pc 20, none, none, none⟩]

theorem clock_zero_run (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    (zero : Discv5.ShellNow.ARM64.System.result .macos clock.value = 0#64) :
    ∃ child events trace, Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
        (childEntry s) events child ∧ Discv5.ShellNow.ARM64.System.ABI (childEntry s) child ∧
      child.readReg64 .x0 = 0#64 ∧
      Completed s clockAPI rngAPI clock random (returnState (child.setPC (sitePC s.pc 15))) trace ∧
      (returnState (child.setPC (sitePC s.pc 15))).readReg64 .x0 = 8#64 ∧
      (returnState (child.setPC (sitePC s.pc 15))).pc = continuation s ∧
      (returnState (child.setPC (sitePC s.pc 15))).sp = s.sp ∧
      Restored s (returnState (child.setPC (sitePC s.pc 15))) ∧
      trace.before = prefixTrace s ∧ trace.clock = events ∧ trace.after = zeroTrace s ∧ trace.length ≤ 41 := by
  obtain ⟨child, events, done, eventBound, result, abi, _, _⟩ := checked_child_run callee entry clock
  have childPC : child.pc = sitePC s.pc 8 := by
    have atReturn := abi.1
    simpa only [Discv5.ShellNow.ARM64.System.continuation, child_link] using atReturn
  have live : child.status = .Running := abi.2.1
  have saved := child_saved_registers abi
  have image := caller_image_after_child entry clock done
  have branch := clock_branch entry random image live childPC
  rw [result, zero] at branch
  simp only [ite_true] at branch
  let current := child.setPC (sitePC s.pc 15)
  have currentPC : current.pc = sitePC s.pc 15 := rfl
  have currentImage : Discv5.ShellNow.ARM64.System.Loaded words s.pc current.mem := image
  have currentLive : current.status = .Running := live
  have currentStack : current.sp = (frame s).base := saved.1
  have aligned : current.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [currentStack]
    exact frame_aligned entry
  have readable : ∀ off, off ∈ [0, 8, 16, 24, 32, 40, 48, 56] →
      current.mem.canRead (current.sp + BitVec.ofNat 64 off) 8 = true := by
    intro off member
    rw [currentStack]
    exact stack_reads_after_child entry clock done off (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega)
  have endRun := epilogue entry random currentImage currentLive currentPC aligned readable
  have savedWords : ∀ k < 4,
      current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k)) = s.readReg64 (Discv5.Bucket.ARM64.saveOrder k).1 ∧
      current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k + 1)) = s.readReg64 (Discv5.Bucket.ARM64.saveOrder k).2 :=
    fun k inside => stack_words_after_child entry clock done k inside
  have restored := restore_properties currentStack savedWords
  have out : (returnState current).readReg64 .x0 = 8#64 := by
    rw [return_status]
    exact saved.2.2.1
  have suffix : Replay s.pc (continuation s) rngAPI (destination s) random child (zeroTrace s) (returnState current) := by
    have joined := branch.append endRun
    simpa only [zeroTrace, currentStack, List.cons_append, List.nil_append] using joined
  have all : Completed s clockAPI rngAPI clock random (returnState current) ⟨prefixTrace s, events, zeroTrace s⟩ :=
    .returned (prepare entry random) (child_pc s) done suffix restored.1
  refine ⟨child, events, _, done, abi, result.trans zero, all, out, restored.1, restored.2.1, restored.2.2, rfl, rfl, rfl, ?_⟩
  change (prefixTrace s).length + events.length + (zeroTrace s).length ≤ 41
  simp [prefixTrace, setupTrace, saveTrace, zeroTrace]
  omega
end Discv5.ShellClock.ARM64.Macos
