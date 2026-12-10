import Proofs.Discv5ShellClockARM64MacosCall
namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def randomAddress (s : State) : State := writeAt s 0 (s.readReg64 (.gpr 19) + 8#64) (s.pc + 4#64)
def randomReady (s : State) : State := writeAt (randomAddress s) 1 32 ((randomAddress s).pc + 4#64)

theorem address_effect (base : Address) (s : State) :
    (program base).evalInst instructions[10]! s = randomAddress s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.addSubImm .W64 .ADD .x0 (.gpr 19) 8 false) s = _
  rw [Discv5.Bucket.ARM64.add_imm]
  rfl

theorem length_effect (base : Address) (s : State) :
    (program base).evalInst instructions[11]! (randomAddress s) = randomReady s := by rfl

theorem random_arguments (s : State) :
    (randomReady s).readReg64 .x0 = s.readReg64 (.gpr 19) + 8#64 ∧
    (randomReady s).readReg64 .x1 = 32#64 := by exact ⟨rfl, rfl⟩

theorem random_setup {clockAPI rngAPI : Address} {initial current : State} (entry : Entry clockAPI rngAPI initial)
    (reply : RandomCompletion) (image : Loaded words initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 10) :
    Replay initial.pc (continuation initial) rngAPI (destination initial) reply current
      [⟨sitePC initial.pc 10, none, none, none⟩, ⟨sitePC initial.pc 11, none, none, none⟩] (randomReady current) := by
  have pc11 : (randomAddress current).pc = sitePC initial.pc 11 := by
    change current.pc + 4#64 = _
    rw [pc, site_advance]
  have h10 := retire reply entry ⟨10, by decide⟩ image running pc (address_effect initial.pc current)
  have image11 : Loaded words initial.pc (randomAddress current).mem := image
  have h11 := retire reply entry ⟨11, by decide⟩ image11 running pc11 (length_effect initial.pc current)
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply current [⟨current.pc, none, none, none⟩] _ at h10
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (randomAddress current) [⟨(randomAddress current).pc, none, none, none⟩] _ at h11
  rw [pc] at h10
  rw [pc11] at h11
  exact h10.append h11
end Discv5.ShellClock.ARM64.Macos
