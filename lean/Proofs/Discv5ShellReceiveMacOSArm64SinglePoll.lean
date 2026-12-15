import Proofs.Discv5ShellReceiveMacOSArm64SingleRecord
import Proofs.Discv5ShellReceiveMacOSArm64Invocation
import Proofs.Discv5ShellReceiveMacOSArm64ServiceReplies
import Proofs.Discv5ShellReceiveMacOSCalls

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (Image armImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)

def pollImport : Image (BitVec 32) := armImages[17]

def beforePoll (base : Address) (s : State) : State :=
  (linkedProgram base).evalInst (invocationInstruction pollImport) s

def atPoll (base : Address) (exports : String → Address) (s : State) :=
  atPlatform pollImport exports (beforePoll base s)

def pollRequest (sp : Address) (mode : WaitPlan) : Request :=
  .common (.poll (sp + 200) 1 (UInt32.ofBitVec ((pollTimeout mode).truncate 32)))

theorem poll_native {base stop : Address} {s : State} {exports : String → Address}
    (mode : WaitPlan) (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 175) (away : s.pc ≠ stop)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (fds : s.readReg64 .x0 = s.sp + 200) (count : s.readReg64 .x1 = 1)
    (timeout : s.readReg64 .x2 = pollTimeout mode) :
    let api := atPoll base exports s
    ∃ stub, Segment base stop s [observe (invocationInstruction pollImport) s] (beforePoll base s) ∧
      ImportedExec base (base - Linked.base) pollImport (beforePoll base s) stub api ∧
      stub.length = 3 ∧ api.pc = exports "_poll" ∧
      request (.common .poll) api = pollRequest s.sp mode ∧ api.mem = s.mem ∧
      api.sp = s.sp ∧ api.status = .Running ∧ Kept s api ∧
      api.readReg64 .lr = sitePC base 176 := by
  have mem : pollImport ∈ armImages := List.getElem_mem (by decide : 17 < armImages.length)
  obtain ⟨trace, caller, imported, size, atAPI, stable, memory, running, link⟩ :=
    invocation_transfer mem image mapped slide pc live away
  refine ⟨trace,caller,imported,size,atAPI,?_,memory,stable,running.trans live,⟨rfl,rfl,rfl⟩,?_⟩
  · change Request.common (.poll (s.readReg64 .x0) (UInt32.ofBitVec ((s.readReg64 .x1).truncate 32))
      (UInt32.ofBitVec ((s.readReg64 .x2).truncate 32))) = _
    rw [fds,count,timeout]
    rfl
  · change s.pc + 4#64 = _
    rw [pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]

theorem poll_resume {base : Address} {s : State}
    (live : s.status = .Running) (link : s.readReg64 .lr = sitePC base 176)
    (abi : ABICompletion) (reply : ServiceReturn) :
    let u := resume s abi reply
    u.pc = sitePC base 176 ∧ u.sp = s.sp ∧ u.readReg64 .x0 = reply.value ∧
      u.mem = reply.memory ∧ u.status = .Running ∧ Kept s u := by
  obtain ⟨pc,sp,value,memory,active,saved⟩ :=
    native_return_aapcs {abi with value := reply.value} s reply.memory
  exact ⟨pc.trans link,sp,value,memory,active.trans live,
    saved 19 (by decide) (by decide),saved 20 (by decide) (by decide),saved 21 (by decide) (by decide)⟩

end Discv5.ShellReceive.MacOS.ARM64
