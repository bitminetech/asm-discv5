import Proofs.Discv5ShellClockARM64WindowsExit

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def prefixTrace (s : State) : List Observation :=
  setupTrace s ++ [⟨sitePC s.pc 5, none, none, none⟩, ⟨sitePC s.pc 6, none, none, none⟩,
    ⟨sitePC s.pc 7, none, none, none⟩]

def returnTrace (s : State) : List Observation :=
  [⟨sitePC s.pc 17, none, none, none⟩,
   ⟨sitePC s.pc 18, some ((frame s).base + 48, 16), none, none⟩,
   ⟨sitePC s.pc 19, some ((frame s).base + 32, 16), none, none⟩,
   ⟨sitePC s.pc 20, some ((frame s).base + 16, 16), none, none⟩,
   ⟨sitePC s.pc 21, some ((frame s).base, 16), none, none⟩,
   ⟨sitePC s.pc 22, none, none, none⟩]

theorem complete_run (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion) :
    ∃ child events trace, Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
        (childEntry s) events child ∧ Discv5.ShellNow.ARM64.System.ABI (childEntry s) child ∧
      child.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows clock.value ∧
      Completed s clockAPI rngAPI clock random (returnState (exitStart s child rngAPI random)) trace ∧
      (returnState (exitStart s child rngAPI random)).readReg64 .x0 = (if random.status = 0#32 then 0#64 else 8#64) ∧
      (returnState (exitStart s child rngAPI random)).pc = continuation s ∧
      (returnState (exitStart s child rngAPI random)).sp = s.sp ∧ Restored s (returnState (exitStart s child rngAPI random)) ∧ trace.length ≤ 46 ∧ trace.after.length ≤ 19 ∧
      trace.before = prefixTrace s ∧ trace.clock = events ∧
      trace.after = ([⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩,
        ⟨sitePC s.pc 10, none, none, none⟩, ⟨sitePC s.pc 11, none, none, none⟩,
        ⟨sitePC s.pc 12, none, none, none⟩, ⟨sitePC s.pc 13, none, none, none⟩,
        ⟨sitePC s.pc 14, none, none, none⟩] ++ importTrace s.pc rngAPI random (callRandom s child)) ++
        statusTrace s random ++ returnTrace s := by
  obtain ⟨child, events, done, eventsBound, result, abi, _, _⟩ := checked_child_run callee entry clock
  have pre := random_prefix entry clock random done abi
  have status := status_path entry clock random done abi
  let current := exitStart s child rngAPI random
  have memory : ∀ a, (frame s).Contains a → current.mem.cells a = (childEntry s).mem.cells a :=
    exit_stack_cells entry clock random done abi
  have frameBase := exit_stack abi rngAPI random
  have aligned : current.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [frameBase]
    exact frame_aligned entry
  have image : Loaded words s.pc current.mem := by
    rw [exit_memory]
    exact after_random_image entry clock random done abi
  have live : current.status = .Running := by
    rw [exit_live]
    exact after_random_live rngAPI random abi
  have pc : current.pc = sitePC s.pc 17 := exit_pc s child rngAPI random
  have readable : ∀ off, off ∈ [0, 8, 16, 24, 32, 40, 48, 56] →
      current.mem.canRead (current.sp + BitVec.ofNat 64 off) 8 = true := by
    intro off member
    rw [frameBase]
    have fits : off + 8 ≤ 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
    have old := stack_reads_after_child entry clock done off fits
    have childSame (j : Nat) (hj : j < 8) :
        current.mem.cells ((frame s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
          (childEntry s).mem.cells ((frame s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      apply memory
      have inside : off + j < (frame s).size := by change off + j < 64; omega
      have := Discv5.Bucket.ARM64.offset_in entry.frameValid inside
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using this
    have equal := Discv5.ENREndpoint.ARM64.canRead_same _ _ childSame
    have oldSame (j : Nat) (hj : j < 8) :
        child.mem.cells ((frame s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
          (childEntry s).mem.cells ((frame s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      apply stack_cells_after_child entry clock done
      have inside : off + j < (frame s).size := by change off + j < 64; omega
      have := Discv5.Bucket.ARM64.offset_in entry.frameValid inside
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using this
    have equalOld := Discv5.ENREndpoint.ARM64.canRead_same _ _ oldSame
    exact equal.trans (equalOld.symm.trans old)
  have savedWords : ∀ k < 4,
      current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k)) = s.readReg64 (Discv5.Bucket.ARM64.saveOrder k).1 ∧
      current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k + 1)) = s.readReg64 (Discv5.Bucket.ARM64.saveOrder k).2 := by
    intro k inside
    have saved := stack_words_after_child entry clock done k inside
    have equal (j : Nat) (fit : j < 8) : current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base j) =
        child.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base j) := by
      apply Discv5.ENREndpoint.ARM64.read64_same
      intro i hi
      have range : (frame s).Contains (Discv5.Bucket.ARM64.slot (frame s).base j + BitVec.ofNat 64 i) := by
        have h : 8 * j + i < (frame s).size := by change 8 * j + i < 64; omega
        have := Discv5.Bucket.ARM64.offset_in entry.frameValid h
        simpa only [Discv5.Bucket.ARM64.slot, BitVec.ofNat_add, BitVec.add_assoc] using this
      exact (memory _ range).trans (stack_cells_after_child entry clock done _ range).symm
    exact ⟨(equal (2*k) (by omega)).trans saved.1, (equal (2*k+1) (by omega)).trans saved.2⟩
  have restored := restore_properties frameBase savedWords
  have endRun := epilogue entry random image live pc aligned readable
  have after := pre.append (status.append endRun)
  have all : Completed s clockAPI rngAPI clock random (returnState current) ⟨prefixTrace s, events, _⟩ :=
    .returned (prepare entry random) (child_pc s) done after restored.1
  refine ⟨child, events, _, done, abi, result, all, ?_, restored.1, restored.2.1, restored.2.2, ?_, ?_, rfl, rfl, ?_⟩
  · rw [return_status]
    exact exit_status abi rngAPI random
  · change (prefixTrace s).length + events.length +
      (([_, _, _, _, _, _, _] ++ importTrace s.pc rngAPI random (callRandom s child)) ++
       statusTrace s random ++ [_, _, _, _, _, _] : List Observation).length ≤ 46
    by_cases zero : random.status = 0#32 <;> simp [prefixTrace, setupTrace, saveTrace, importTrace, statusTrace, zero] <;> omega
  · change (([_, _, _, _, _, _, _] ++ importTrace s.pc rngAPI random (callRandom s child)) ++
       statusTrace s random ++ [_, _, _, _, _, _] : List Observation).length ≤ 19
    by_cases zero : random.status = 0#32 <;> simp [importTrace, statusTrace, zero]
  · have csp : current.sp = (frame s).base := frameBase
    simp only [returnTrace, csp, List.append_assoc]

end Discv5.ShellClock.ARM64.Windows
