import Proofs.Discv5ShellClockARM64WindowsCall

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant)
open Discv5.ShellNow.ARM64.System (Loaded)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def randomHandle (s : State) : State := writeAt s 0 0 (s.pc + 4#64)
def randomAddress (s : State) : State := writeAt (randomHandle s) 1 (s.readReg64 (.gpr 19) + 8#64) ((randomHandle s).pc + 4#64)
def randomLength (s : State) : State := writeAt (randomAddress s) 2 32 ((randomAddress s).pc + 4#64)
def randomReady (s : State) : State := writeAt (randomLength s) 3 2 ((randomLength s).pc + 4#64)

theorem handle_effect (base : Address) (s : State) :
    (program base).evalInst instructions[10]! s = randomHandle s := by
  change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.constant 0 0) s = _
  rw [eval_constant _ 0 0 (by decide)]
  rfl

theorem address_effect (base : Address) (s : State) :
    (program base).evalInst instructions[11]! (randomHandle s) = randomAddress s := by
  change (Discv5.Bucket.ARM64.program base).evalInst
    (.addSubImm .W64 .ADD .x1 (.gpr 19) 8 false) (randomHandle s) = _
  rw [Discv5.Bucket.ARM64.add_imm]
  rfl

theorem length_effect (base : Address) (s : State) :
    (program base).evalInst instructions[12]! (randomAddress s) = randomLength s := by
  rfl

theorem flags_effect (base : Address) (s : State) :
    (program base).evalInst instructions[13]! (randomLength s) = randomReady s := by
  rfl

theorem random_arguments (s : State) :
    (randomReady s).readReg64 .x0 = 0#64 ∧
    (randomReady s).readReg64 .x1 = s.readReg64 (.gpr 19) + 8#64 ∧
    (randomReady s).readReg64 .x2 = 32#64 ∧ (randomReady s).readReg64 .x3 = 2#64 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem random_setup {clockAPI rngAPI : Address} {initial current : State} (entry : Entry clockAPI rngAPI initial)
    (reply : RandomCompletion) (image : Loaded words initial.pc current.mem) (running : current.status = .Running)
    (pc : current.pc = sitePC initial.pc 10) :
    Replay initial.pc (continuation initial) rngAPI (destination initial) reply current
      [⟨sitePC initial.pc 10, none, none, none⟩, ⟨sitePC initial.pc 11, none, none, none⟩,
       ⟨sitePC initial.pc 12, none, none, none⟩, ⟨sitePC initial.pc 13, none, none, none⟩] (randomReady current) := by
  have pc11 : (randomHandle current).pc = sitePC initial.pc 11 := by
    change current.pc + 4#64 = _
    rw [pc, site_advance]
  have pc12 : (randomAddress current).pc = sitePC initial.pc 12 := by
    change (randomHandle current).pc + 4#64 = _
    rw [pc11, site_advance]
  have pc13 : (randomLength current).pc = sitePC initial.pc 13 := by
    change (randomAddress current).pc + 4#64 = _
    rw [pc12, site_advance]
  have h10 := retire reply entry ⟨10, by decide⟩ image running pc (handle_effect initial.pc current)
  have image11 : Loaded words initial.pc (randomHandle current).mem := image
  have h11 := retire reply entry ⟨11, by decide⟩ image11 running pc11 (address_effect initial.pc current)
  have image12 : Loaded words initial.pc (randomAddress current).mem := image
  have h12 := retire reply entry ⟨12, by decide⟩ image12 running pc12 (length_effect initial.pc current)
  have image13 : Loaded words initial.pc (randomLength current).mem := image
  have h13 := retire reply entry ⟨13, by decide⟩ image13 running pc13 (flags_effect initial.pc current)
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply current [⟨current.pc, none, none, none⟩] _ at h10
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (randomHandle current) [⟨(randomHandle current).pc, none, none, none⟩] _ at h11
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (randomAddress current) [⟨(randomAddress current).pc, none, none, none⟩] _ at h12
  change Replay initial.pc (continuation initial) rngAPI (destination initial) reply (randomLength current) [⟨(randomLength current).pc, none, none, none⟩] _ at h13
  rw [pc] at h10
  rw [pc11] at h11
  rw [pc12] at h12
  rw [pc13] at h13
  exact h10.append (h11.append (h12.append h13))

end Discv5.ShellClock.ARM64.Windows
