import Proofs.Discv5ShellClockARM64MacosChild
import Proofs.Discv5ShellClockARM64MacosStore
import Proofs.Discv5ShellClockARM64MacosRandomSetup

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def positiveBranch (s child : State) : State := child.setPC (sitePC s.pc 9)
def storedTime (s child : State) : State := timestampStored (positiveBranch s child)

theorem positive_prefix {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s) (clock : Discv5.ShellNow.ARM64.System.Completion)
    (random : RandomCompletion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child)
    (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child)
    (positive : child.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) rngAPI (destination s) random child
      [⟨sitePC s.pc 8, none, none, none⟩,
       ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩] (storedTime s child) ∧
    Loaded words s.pc (storedTime s child).mem ∧
    (storedTime s child).mem.canWrite (destination s + 8#64) 32 = true := by
  have childPC : child.pc = sitePC s.pc 8 := by
    simpa only [Discv5.ShellNow.ARM64.System.continuation, child_link] using abi.1
  have live : child.status = .Running := abi.2.1
  have image := caller_image_after_child entry clock done
  have saved := child_saved_registers abi
  have branch := clock_branch entry random image live childPC
  simp only [positive, ite_false] at branch
  have pointer : (positiveBranch s child).readReg64 (.gpr 19) = destination s := saved.2.1
  have grant : (positiveBranch s child).mem.canWrite (destination s) 8 = true := by
    simpa using tick_write_after_child entry clock done 0 8 (by decide)
  have stored := store_timestamp entry random (current := positiveBranch s child) image live (by rfl) pointer grant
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

end Discv5.ShellClock.ARM64.Macos
