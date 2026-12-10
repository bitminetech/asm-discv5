import Proofs.Discv5ShellClockARM64MacosLoader

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def readyRandom (s child : State) : State := randomReady (storedTime s child)
def callRandom (s child : State) : State := rngCall s.pc (readyRandom s child)
def afterRandom (s child : State) (rngAPI : Address) (random : RandomCompletion) : State :=
  random.state (importedCall s.pc rngAPI (callRandom s child))

theorem random_prefix {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child)
    (positive : child.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) rngAPI (destination s) random child
      ([⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩,
        ⟨sitePC s.pc 10, none, none, none⟩, ⟨sitePC s.pc 11, none, none, none⟩,
        ⟨sitePC s.pc 12, none, none, none⟩] ++ importTrace s.pc rngAPI random (callRandom s child))
      (afterRandom s child rngAPI random) := by
  obtain ⟨pre, image, grant⟩ := positive_prefix entry clock random done abi positive
  have live : (storedTime s child).status = .Running := abi.2.1
  have pc10 : (storedTime s child).pc = sitePC s.pc 10 := by
    change sitePC s.pc 9 + 4#64 = _
    rw [site_advance]
  have setup := random_setup entry random image live pc10
  have pc12 : (readyRandom s child).pc = sitePC s.pc 12 := by
    change (storedTime s child).pc + 4#64 + 4#64 = _
    rw [pc10]
    simp [sitePC, BitVec.add_assoc]
  have readyImage : Loaded words s.pc (readyRandom s child).mem := image
  have readyLive : (readyRandom s child).status = .Running := live
  have call := call_import random entry readyImage readyLive pc12
  have saved := child_saved_registers abi
  have ptr : (storedTime s child).readReg64 (.gpr 19) = destination s := saved.2.1
  have args : CallPermitted (callRandom s child) (destination s) := by
    unfold CallPermitted
    have vals := random_arguments (storedTime s child)
    change (readyRandom s child).readReg64 .x0 = destination s + 8#64 ∧
      (readyRandom s child).readReg64 .x1 = 32#64 ∧
      (storedTime s child).mem.canWrite (destination s + 8#64) 32 = true
    rw [← ptr]
    exact ⟨vals.1, vals.2, by rw [ptr]; exact grant⟩
  have loaded : Loaded importWords (importPC s.pc) (callRandom s child).mem := import_after_store entry clock done abi
  have slot := slot_after_store entry clock done abi
  have imported := execute_import random entry loaded slot.1 slot.2 readyLive rfl rfl args
  exact pre.append (setup.append (call.append imported))
end Discv5.ShellClock.ARM64.Macos
