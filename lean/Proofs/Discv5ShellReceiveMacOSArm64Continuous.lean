import Proofs.Discv5ShellReceiveMacOSArm64Invocation
import Proofs.Discv5ShellReceiveMacOSArm64ClockPlan

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (Image armImages)

def continuousImport : Image (BitVec 32) := armImages[1]

def beforeContinuous (base : Address) (s : State) : State :=
  (linkedProgram base).evalInst (invocationInstruction continuousImport) s

def atContinuous (base : Address) (exports : String → Address) (s : State) :=
  atPlatform continuousImport exports (beforeContinuous base s)

def returnedContinuous (base : Address) (exports : String → Address) (s : State)
    (abi : ABICompletion) :=
  nativeReturn abi (atContinuous base exports s) s.mem

theorem continuous_call {base stop : Address} {s : State} {exports : String → Address}
    (abi : ABICompletion) (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 23) (away : s.pc ≠ stop)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0) :
    let api := atContinuous base exports s
    let u := returnedContinuous base exports s abi
    ∃ stub, Segment base stop s [observe (invocationInstruction continuousImport) s]
        (beforeContinuous base s) ∧
      ImportedExec base (base - Linked.base) continuousImport (beforeContinuous base s) stub api ∧
      stub.length = 3 ∧ api.pc = exports "_mach_continuous_time" ∧
      request .continuous api = .continuous ∧
      u.pc = sitePC base 24 ∧ u.status = .Running ∧ u.sp = s.sp ∧
      u.readReg64 .x0 = abi.value ∧ u.mem = s.mem ∧
      u.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have mem : continuousImport ∈ armImages := List.getElem_mem (by decide : 1 < armImages.length)
  obtain ⟨trace, caller, imported, count, atAPI, _, _, _, _⟩ :=
    invocation_transfer mem image mapped slideAligned pc live away
  refine ⟨trace, caller, imported, count, atAPI, rfl, ?_, live, rfl, rfl, rfl, rfl, rfl⟩
  change s.pc + 4#64 = base + 96#64
  rw [pc]
  change base + 92#64 + 4#64 = base + 96#64
  rw [BitVec.add_assoc]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
