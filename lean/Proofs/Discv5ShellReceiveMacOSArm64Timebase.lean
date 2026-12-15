import Proofs.Discv5ShellReceiveMacOSArm64TimebaseArgs
import Proofs.Discv5ShellReceiveMacOSArm64Errno
import Proofs.Discv5ShellReceiveMacOSArm64HorizonRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (Image armImages)

def timebaseImport : Image (BitVec 32) := armImages[0]

def beforeTimebase (base : Address) (s : State) : State :=
  (linkedProgram base).evalInst (invocationInstruction timebaseImport) s

def atTimebase (base : Address) (exports : String → Address) (s : State) :=
  atPlatform timebaseImport exports (beforeTimebase base s)

def returnedTimebase (base : Address) (exports : String → Address) (s : State)
    (params : ClockInputs) (abi : ABICompletion) :=
  resume (atTimebase base exports s) abi
    (timebaseReturn s.mem (s.sp + 216) params.numerator params.denominator)

theorem timebase_call {base stop : Address} {s : State} {exports : String → Address}
    (params : ClockInputs) (abi : ABICompletion)
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 12) (away : s.pc ≠ stop)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0)
    (arg : s.readReg64 .x0 = s.sp + 216) :
    let atAPI := atTimebase base exports s
    let u := returnedTimebase base exports s params abi
    ∃ stub, Segment base stop s [observe (invocationInstruction timebaseImport) s]
        (beforeTimebase base s) ∧
      ImportedExec base (base - Linked.base) timebaseImport (beforeTimebase base s) stub atAPI ∧
      stub.length = 3 ∧ atAPI.pc = exports "_mach_timebase_info" ∧
      request .timebase atAPI = .timebase (s.sp + 216) ∧
      u.pc = sitePC base 13 ∧ u.status = .Running ∧ u.sp = s.sp ∧
      u.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      u.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      u.mem.read32 (s.sp + 220) = params.denominator ∧
      u.mem.read32 (s.sp + 216) = params.numerator := by
  have mem : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  obtain ⟨trace, caller, imported, count, atAPI, _, _, _, _⟩ :=
    invocation_transfer mem image mapped slideAligned pc live away
  refine ⟨trace, caller, imported, count, atAPI, ?_, ?_, live, rfl, rfl, rfl, ?_, ?_⟩
  · exact congrArg Request.timebase arg
  · change s.pc + 4#64 = base + 52#64
    rw [pc]
    change base + 48#64 + 4#64 = base + 52#64
    rw [BitVec.add_assoc]
    rfl
  · change ((s.mem.write32 (s.sp + 216) params.numerator).write32
      (s.sp + 216 + 4) params.denominator).read32 (s.sp + 220) = _
    rw [BitVec.add_assoc]
    exact read_errno_write _ _ _
  · let a := s.sp + 216
    change ((s.mem.write32 a params.numerator).write32 (a + 4) params.denominator).read32 a = _
    rw [show ∀ m : Memory, (m.write32 (a + 4) params.denominator).read32 a = m.read32 a from by
      intro m
      simp [Memory.write32, Memory.read32, Memory.read8, Memory.write8,
        BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_right_inj]]
    exact read_errno_write _ _ _

end Discv5.ShellReceive.MacOS.ARM64
