import Proofs.Discv5ShellClockARM64MacosAfterRandom
import Proofs.Discv5ShellClockARM64MacosEpilogue

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def postBranch (s child : State) (rngAPI : Address) (random : RandomCompletion) : State :=
  (afterRandom s child rngAPI random).setPC (if random.status = 0#32 then sitePC s.pc 14 else sitePC s.pc 15)
def exitStart (s child : State) (rngAPI : Address) (random : RandomCompletion) : State :=
  if random.status = 0#32 then setSuccess (postBranch s child rngAPI random) else postBranch s child rngAPI random
def statusTrace (s : State) (random : RandomCompletion) : List Observation :=
  [⟨sitePC s.pc 13, none, none, none⟩] ++ if random.status = 0#32 then [⟨sitePC s.pc 14, none, none, none⟩] else []

theorem status_path {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    Replay s.pc (continuation s) rngAPI (destination s) random (afterRandom s child rngAPI random)
      (statusTrace s random) (exitStart s child rngAPI random) := by
  have image := after_random_image entry clock random done abi
  have live := after_random_live rngAPI random abi
  have branch := status_branch entry random image live (after_random_pc s child rngAPI random)
  have test : (afterRandom s child rngAPI random).readReg .W32 .x0 = 0#64 ↔ random.status = 0#32 := by
    rw [after_random_status]
    constructor
    · intro h
      have h' := congrArg (fun x : BitVec 64 => x.truncate 32) h
      simpa using h'
    · intro h; simp [h]
  by_cases zero : random.status = 0#32
  · have testZero := test.mpr zero
    simp only [testZero, ite_true] at branch
    have step := success_step entry random (current := postBranch s child rngAPI random) image live (by simp [postBranch, zero, State.setPC])
    simp only [postBranch, zero, ite_true] at step
    simpa [statusTrace, exitStart, postBranch, zero] using branch.append step
  · have testNonzero : (afterRandom s child rngAPI random).readReg .W32 .x0 ≠ 0#64 := fun h => zero (test.mp h)
    simp only [testNonzero, ite_false] at branch
    simpa [statusTrace, exitStart, postBranch, zero] using branch
theorem exit_memory (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (exitStart s child rngAPI random).mem = (afterRandom s child rngAPI random).mem := by
  unfold exitStart
  split <;> rfl

theorem imported_call_pointer (base api : Address) (u : State) :
    (importedCall base api u).readReg64 .x0 = u.readReg64 .x0 := by rfl

theorem exit_stack_cells {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    ∀ a, (frame s).Contains a → (exitStart s child rngAPI random).mem.cells a = (childEntry s).mem.cells a := by
  intro a inFrame
  have pointer : (importedCall s.pc rngAPI (callRandom s child)).readReg64 .x0 = destination s + 8#64 :=
    (imported_call_pointer s.pc rngAPI (callRandom s child)).trans (ready_pointer abi)
  have outputPointer : (positiveBranch s child).readReg64 (.gpr 19) = destination s := (child_saved_registers abi).2.1
  have randomFrame := stack_cells_after_random entry random pointer a inFrame
  have storedFrame := stack_cells_after_tick entry outputPointer a inFrame
  have childFrame := stack_cells_after_child entry clock done a inFrame
  have all : (afterRandom s child rngAPI random).mem.cells a = (childEntry s).mem.cells a :=
    randomFrame.trans (storedFrame.trans childFrame)
  rw [exit_memory]
  exact all

theorem exit_stack {s child : State} (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child)
    (rngAPI : Address) (random : RandomCompletion) : (exitStart s child rngAPI random).sp = (frame s).base := by
  have stack := (child_saved_registers abi).1
  by_cases zero : random.status = 0#32 <;> simpa [exitStart, postBranch, zero, setSuccess,
    afterRandom, importedCall, addressLoaded, pageLoaded, callRandom, rngCall, readyRandom, randomReady,
    randomAddress, storedTime, timestampStored, positiveBranch,
    RandomCompletion.state, Discv5.Model.NodeCount.ARM64.writeAt,
    State.setPC, State.advancePC, State.writeReg64, State.setMem] using stack

theorem exit_pc (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (exitStart s child rngAPI random).pc = sitePC s.pc 15 := by
  by_cases zero : random.status = 0#32 <;> simp [exitStart, postBranch, zero, setSuccess,
    Discv5.Model.NodeCount.ARM64.writeAt, State.setPC, site_advance]

theorem random_state_x20 (random : RandomCompletion) (u : State) :
    (random.state u).readReg64 (.gpr 20) = u.readReg64 (.gpr 20) := by rfl

theorem imported_x20 (base api : Address) (u : State) :
    (importedCall base api u).readReg64 (.gpr 20) = u.readReg64 (.gpr 20) := by rfl

theorem call_random_x20 (s child : State) :
    (callRandom s child).readReg64 (.gpr 20) = (storedTime s child).readReg64 (.gpr 20) := by rfl

theorem stored_x20 (s child : State) :
    (storedTime s child).readReg64 (.gpr 20) = child.readReg64 (.gpr 20) := by rfl

theorem after_random_x20 (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (afterRandom s child rngAPI random).readReg64 (.gpr 20) = child.readReg64 (.gpr 20) := by
  change (random.state (importedCall s.pc rngAPI (callRandom s child))).readReg64 (.gpr 20) = _
  rw [random_state_x20, imported_x20, call_random_x20, stored_x20]

theorem exit_status {s child : State} (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child)
    (rngAPI : Address) (random : RandomCompletion) : (exitStart s child rngAPI random).readReg64 (.gpr 20) =
      if random.status = 0#32 then 0#64 else 8#64 := by
  have saved := (child_saved_registers abi).2.2.1
  have value := after_random_x20 s child rngAPI random
  by_cases zero : random.status = 0#32 <;> simp [exitStart, postBranch, zero, setSuccess,
    Discv5.Model.NodeCount.ARM64.writeAt, State.setPC, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write] at * <;> assumption

theorem exit_live (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (exitStart s child rngAPI random).status = (afterRandom s child rngAPI random).status := by
  unfold exitStart
  split <;> rfl
end Discv5.ShellClock.ARM64.Macos
