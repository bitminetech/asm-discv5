import Proofs.Discv5ShellClockARM64LinuxZero

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

def positiveBranch (s child : State) : State := child.setPC (sitePC s.pc 9)
def storedTime (s child : State) : State := timestampStored (positiveBranch s child)

theorem positive_prefix {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child)
    (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child)
    (nonzero : child.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) random child
      [⟨sitePC s.pc 8, none, none, none⟩,
       ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩] (storedTime s child) ∧
    ImageLoaded s.pc (storedTime s child).mem ∧
    (storedTime s child).mem.canWrite (destination s + 8#64) 32 = true := by
  have childPC : child.pc = sitePC s.pc 8 := by
    simpa only [Discv5.ShellNow.ARM64.Linux.continuation, child_link] using abi.1
  have live : child.status = .Running := abi.2.1
  have image := caller_image_after_child entry clock done
  have saved := child_saved_registers abi
  have branch := clock_branch entry random image live childPC
  simp only [nonzero, ite_false] at branch
  have pointer : (positiveBranch s child).readReg64 (.gpr 19) = destination s := saved.2.1
  have grant : (positiveBranch s child).mem.canWrite (destination s) 8 = true := by
    simpa using tick_write_after_child entry clock done 0 8 (by decide)
  have stored := store_timestamp entry random (current := positiveBranch s child) image live rfl pointer grant
  have codeSame : ∀ a, (code s).Contains a → (positiveBranch s child).mem.cells a = s.mem.cells a :=
    fun a inCode => code_cells_after_child entry clock done a inCode
  have nextImage := image_after_tick_store entry codeSame pointer
  have entropyGrant : (positiveBranch s child).mem.canWrite (destination s + 8#64) 32 = true := by
    simpa using tick_write_after_child entry clock done 8 32 (by decide)
  have finalGrant : (storedTime s child).mem.canWrite (destination s + 8#64) 32 = true := by
    change ((positiveBranch s child).mem.write64 ((positiveBranch s child).readReg64 (.gpr 19)) ((positiveBranch s child).readReg64 .x0)).canWrite _ _ = true
    rw [pointer]
    unfold Memory.canWrite at entropyGrant ⊢
    rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_allPerm]
    exact entropyGrant
  exact ⟨branch.append stored, nextImage, finalGrant⟩

def readyRandom (s child : State) : State := randomReady (storedTime s child)
def afterRandom (s child : State) (random : RandomReply) : State :=
  let ready := readyRandom s child
  ((ready.setMem (randomMemory random ready.mem (ready.readReg64 .x0))).writeReg64 .x0 random.status).advancePC

theorem random_prefix {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child)
    (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child)
    (nonzero : child.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) random child
      [⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩,
       ⟨sitePC s.pc 10, none, none, none⟩, ⟨sitePC s.pc 11, none, none, none⟩,
       ⟨sitePC s.pc 12, none, none, none⟩, ⟨sitePC s.pc 13, none, none, none⟩,
       ⟨sitePC s.pc 14, none, none, some ⟨278, destination s + 8#64, 32, 0,
         random.bytes.zipIdx.map (fun (_, n) => destination s + 8#64 + BitVec.ofNat 64 n)⟩⟩]
      (afterRandom s child random) := by
  obtain ⟨pre, image, grant⟩ := positive_prefix entry clock random done abi nonzero
  have live : (storedTime s child).status = .Running := abi.2.1
  have pc10 : (storedTime s child).pc = sitePC s.pc 10 := by
    change sitePC s.pc 9 + 4#64 = _
    rw [site_advance]
  have setup := random_setup entry random image live pc10
  have pc14 : (readyRandom s child).pc = sitePC s.pc 14 := by
    change ((randomFlags (storedTime s child)).pc + 4#64) = _
    change sitePC s.pc 9 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp [sitePC, BitVec.add_assoc]
  have saved := child_saved_registers abi
  have pointer : (readyRandom s child).readReg64 .x0 = destination s + 8#64 := by
    change (randomReady (storedTime s child)).readReg64 .x0 = _
    rw [(random_arguments (storedTime s child)).2.1]
    change child.readReg64 (.gpr 19) + 8#64 = _
    rw [saved.2.1]
  have readyImage : ImageLoaded s.pc (readyRandom s child).mem := image
  have readyLive : (readyRandom s child).status = .Running := live
  have readyGrant : (readyRandom s child).mem.canWrite ((readyRandom s child).readReg64 .x0) 32 = true := by
    rw [pointer]
    exact grant
  have args := random_arguments (storedTime s child)
  have sys := syscall_replay entry random readyImage readyLive pc14 args.1 args.2.2.1 args.2.2.2 readyGrant
  rw [pointer] at sys
  have joined := pre.append (setup.append sys)
  simpa only [afterRandom, pointer] using joined

theorem code_cells_after_store {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    ∀ a, (code s).Contains a → (storedTime s child).mem.cells a = s.mem.cells a := by
  intro a inCode
  have ptr : (positiveBranch s child).readReg64 (.gpr 19) = destination s := (child_saved_registers abi).2.1
  have apart : ¬ Discv5.ShellSockaddr.ARM64.Within (destination s) 8 a := by
    rintro ⟨i, hi, eq⟩
    have inTick : (tick s).Contains a := by
      rw [eq]
      apply Discv5.Bucket.ARM64.offset_in entry.tickValid
      change i < 40
      omega
    exact (entry.codeApart (tick s) (by simp)).1 a inCode inTick
  change ((positiveBranch s child).mem.write64 ((positiveBranch s child).readReg64 (.gpr 19)) _).cells a = _
  rw [ptr, Discv5.Bucket.ARM64.write64_outside _ _ _ _ apart]
  exact code_cells_after_child entry clock done a inCode

theorem after_random_image {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    ImageLoaded s.pc (afterRandom s child random).mem := by
  have saved := child_saved_registers abi
  have pointer : (readyRandom s child).readReg64 .x0 = destination s + 8#64 := by
    change (randomReady (storedTime s child)).readReg64 .x0 = _
    rw [(random_arguments (storedTime s child)).2.1]
    change child.readReg64 (.gpr 19) + 8#64 = _
    rw [saved.2.1]
  apply image_after_entropy entry random (current := readyRandom s child) ?_ pointer
  intro a code
  exact code_cells_after_store entry clock done abi a code

theorem after_random_status (s child : State) (random : RandomReply) :
    (afterRandom s child random).readReg64 .x0 = random.status := by rfl

theorem after_random_pc (s child : State) (random : RandomReply) :
    (afterRandom s child random).pc = sitePC s.pc 15 := by
  change sitePC s.pc 9 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
  simp [sitePC, BitVec.add_assoc]

def postCompare (s child : State) (random : RandomReply) : State :=
  (compared (afterRandom s child random)).setPC (if random.full then sitePC s.pc 17 else sitePC s.pc 18)

def exitStart (s child : State) (random : RandomReply) : State :=
  if random.full then setSuccess (postCompare s child random) else postCompare s child random

def statusTrace (s : State) (random : RandomReply) : List Observation :=
  [⟨sitePC s.pc 15, none, none, none⟩, ⟨sitePC s.pc 16, none, none, none⟩] ++
    if random.full then [⟨sitePC s.pc 17, none, none, none⟩] else []

theorem status_path {s child : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    Replay s.pc (continuation s) random (afterRandom s child random) (statusTrace s random) (exitStart s child random) := by
  have image := after_random_image entry clock random done abi
  have live : (afterRandom s child random).status = .Running := abi.2.1
  have comparison := compare_branch entry random image live (after_random_pc s child random)
  simp only [after_random_status, random_status_eq_full] at comparison
  by_cases full : random.full
  · simp only [full, ite_true, statusTrace, exitStart, postCompare] at *
    have image17 : ImageLoaded s.pc ((compared (afterRandom s child random)).setPC (sitePC s.pc 17)).mem := image
    have live17 : ((compared (afterRandom s child random)).setPC (sitePC s.pc 17)).status = .Running := live
    have step := success_step entry random image17 live17 rfl
    exact comparison.append step
  · simpa only [full, ite_false, statusTrace, exitStart, postCompare, List.append_nil] using comparison

theorem exit_stack_cells {s child : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) (random : RandomReply)
    {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child) :
    ∀ a, (frame s).Contains a → (exitStart s child random).mem.cells a = (childEntry s).mem.cells a := by
  intro a inFrame
  have saved := child_saved_registers abi
  have pointer : (readyRandom s child).readReg64 .x0 = destination s + 8#64 := by
    change (randomReady (storedTime s child)).readReg64 .x0 = _
    rw [(random_arguments (storedTime s child)).2.1]
    change child.readReg64 (.gpr 19) + 8#64 = _
    rw [saved.2.1]
  have outputPointer : (positiveBranch s child).readReg64 (.gpr 19) = destination s := saved.2.1
  have randomFrame := stack_cells_after_random entry random pointer a inFrame
  have storedFrame := stack_cells_after_tick entry outputPointer a inFrame
  have childFrame := stack_cells_after_child entry clock done a inFrame
  have all : (afterRandom s child random).mem.cells a = (childEntry s).mem.cells a :=
    randomFrame.trans (storedFrame.trans childFrame)
  by_cases full : random.full <;> simpa [exitStart, postCompare, full, setSuccess, compared,
    Discv5.Model.NodeCount.ARM64.writeAt, State.setPC, State.writeReg64] using all

theorem exit_stack {s child : State} (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child)
    (random : RandomReply) : (exitStart s child random).sp = (frame s).base := by
  have stack := (child_saved_registers abi).1
  by_cases full : random.full <;> simpa [exitStart, postCompare, full, setSuccess, compared,
    afterRandom, readyRandom, randomReady, randomFlags, randomLength, randomAddress, storedTime,
    timestampStored, positiveBranch, Discv5.Model.NodeCount.ARM64.writeAt,
    State.setPC, State.advancePC, State.writeReg64, State.setMem] using stack

theorem exit_pc (s child : State) (random : RandomReply) : (exitStart s child random).pc = sitePC s.pc 18 := by
  by_cases full : random.full <;> simp [exitStart, postCompare, full, setSuccess,
    Discv5.Model.NodeCount.ARM64.writeAt, State.setPC, site_advance]

theorem exit_status {s child : State} (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child)
    (random : RandomReply) : (exitStart s child random).readReg64 (.gpr 20) =
      if random.full then 0#64 else 8#64 := by
  have saved := (child_saved_registers abi).2.2.1
  by_cases full : random.full <;> simp [exitStart, postCompare, full, setSuccess, compared,
    afterRandom, readyRandom, randomReady, randomFlags, randomLength, randomAddress, storedTime,
    timestampStored, positiveBranch, Discv5.Model.NodeCount.ARM64.writeAt,
    State.setPC, State.advancePC, State.writeReg64, State.setMem, State.readReg64,
    RegFile.read, RegFile.write] at * <;> assumption

theorem exit_memory (s child : State) (random : RandomReply) :
    (exitStart s child random).mem = (afterRandom s child random).mem := by
  unfold exitStart
  split <;> rfl

theorem exit_live (s child : State) (random : RandomReply) :
    (exitStart s child random).status = (afterRandom s child random).status := by
  unfold exitStart
  split <;> rfl

def randomTrace (s : State) (random : RandomReply) : List Observation :=
  [⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩,
   ⟨sitePC s.pc 10, none, none, none⟩, ⟨sitePC s.pc 11, none, none, none⟩,
   ⟨sitePC s.pc 12, none, none, none⟩, ⟨sitePC s.pc 13, none, none, none⟩,
   ⟨sitePC s.pc 14, none, none, some ⟨278, destination s + 8#64, 32, 0,
     random.bytes.zipIdx.map (fun (_, n) => destination s + 8#64 + BitVec.ofNat 64 n)⟩⟩]

def returnTrace (s : State) : List Observation :=
  [⟨sitePC s.pc 18, none, none, none⟩,
   ⟨sitePC s.pc 19, some ((frame s).base + 48, 16), none, none⟩,
   ⟨sitePC s.pc 20, some ((frame s).base + 32, 16), none, none⟩,
   ⟨sitePC s.pc 21, some ((frame s).base + 16, 16), none, none⟩,
   ⟨sitePC s.pc 22, some ((frame s).base, 16), none, none⟩,
   ⟨sitePC s.pc 23, none, none, none⟩]

set_option maxHeartbeats 2500000 in
theorem positive_run (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) (nonzero : Discv5.ShellNow.reference clock.reply ≠ 0#64) :
    ∃ child events trace, Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
        (childEntry s) events child ∧ Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) child ∧
      child.readReg64 .x0 = Discv5.ShellNow.reference clock.reply ∧
      Completed s clock random (returnState (exitStart s child random)) trace ∧
      (returnState (exitStart s child random)).readReg64 .x0 = (if random.full then 0#64 else 8#64) ∧
      (returnState (exitStart s child random)).pc = continuation s ∧
      (returnState (exitStart s child random)).sp = s.sp ∧ Restored s (returnState (exitStart s child random)) ∧ trace.length ≤ 41 ∧
      trace.before = prefixTrace s ∧ trace.clock = events ∧
      trace.after = randomTrace s random ++ statusTrace s random ++ returnTrace s := by
  obtain ⟨child, events, done, eventsBound, result, abi, _⟩ := checked_child_run callee entry clock
  have childNonzero : child.readReg64 .x0 ≠ 0#64 := by rw [result]; exact nonzero
  have pre := random_prefix entry clock random done abi childNonzero
  have status := status_path entry clock random done abi
  let current := exitStart s child random
  have memory : ∀ a, (frame s).Contains a → current.mem.cells a = (childEntry s).mem.cells a :=
    exit_stack_cells entry clock random done abi
  have frameBase := exit_stack abi random
  have aligned : current.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [frameBase]
    exact frame_aligned entry
  have image : ImageLoaded s.pc current.mem := by
    rw [exit_memory]
    exact after_random_image entry clock random done abi
  have live : current.status = .Running := by
    rw [exit_live]
    exact abi.2.1
  have pc : current.pc = sitePC s.pc 18 := exit_pc s child random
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
  have all : Completed s clock random (returnState current) ⟨prefixTrace s, events, _⟩ :=
    .returned (prepare entry random) (child_pc s) (child_link s) done after restored.1
  refine ⟨child, events, _, done, abi, result, all, ?_, restored.1, restored.2.1, restored.2.2, ?_, rfl, rfl, ?_⟩
  · rw [return_status]
    exact exit_status abi random
  · change (prefixTrace s).length + events.length +
      ([_ , _, _, _, _, _, _] ++ statusTrace s random ++ [_, _, _, _, _, _] : List Observation).length ≤ 41
    by_cases full : random.full <;> simp [prefixTrace, setupTrace, saveTrace, statusTrace, full] <;> omega
  · have csp : current.sp = (frame s).base := frameBase
    simp only [randomTrace, returnTrace, csp, List.append_assoc]

end Discv5.ShellClock.ARM64.Linux
