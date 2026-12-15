import Proofs.Discv5ShellReceiveMacOSArm64ErrorExit
import Proofs.Discv5ShellReceiveMacOSArm64ReceiveNative

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest)

def atFailure (base : Address) (exports : String → Address) (process : ProcessView)
    (s : State) (abi : ABICompletion) {req : ReceiveRequest} (received : NativeReceive req) : State :=
  (completedReceive base exports process s abi received).setPC (base + 836)

/-- A failed nonblocking receive can have touched the payload and sender buffers.
    The native copyout is kept intact except for the three words of the IDLE header. -/
theorem receive_failed_exit {base stop : Address} {exports : String → Address}
    {s : State} {req : ReceiveRequest} {process : ProcessView} {received : NativeReceive req}
    (abi errorABI : ABICompletion) (errno : UInt32) {writes}
    (failed : received.reply = .failed errno writes)
    (image : Loaded Linked.words base s.mem)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + 752) (live : s.status = .Running) (aligned : s.spAligned = true)
    (loans : IdleLoans base stop (receiveReturn process s received).memory s.sp (s.readReg64 (.gpr 21)))
    (imports : ResolvedImports (base - Linked.base) exports (receiveReturn process s received).memory)
    (readable : (receiveReturn process s received).memory.canRead process.errnoAddress 4 = true) :
    let u := completedReceive base exports process s abi received
    let v := atFailure base exports process s abi received
    let out := returnedError base exports v errorABI process
    ∃ first second tail,
      Segment base stop s [observe (invocationInstruction receiveImport) s] (beforeReceiveStub base s) ∧
      ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base s) first
        (atReceive base exports s) ∧ (atReceive base exports s).pc = exports "_recvfrom" ∧
      Segment base stop u [observe receiveSign u, observe (invocationInstruction errnoImport) v]
        (beforeErrnoStub base v) ∧
      ImportedExec base (base - Linked.base) errnoImport (beforeErrnoStub base v) second
        (atErrno base exports v) ∧ (atErrno base exports v).pc = exports "___error" ∧
      Segment base stop (resumedErrno base exports v errorABI process) tail out ∧
      first.length = 3 ∧ second.length = 3 ∧ tail.length = 13 ∧
      out.mem = idleBytes (receiveReturn process s received).memory (s.readReg64 (.gpr 21))
        (errno.toBitVec.zeroExtend 64) ∧ out.readReg64 .x0 = 0 ∧ out.sp = s.sp + 272 := by
  have away : s.pc ≠ stop := by
    rw [pc]
    exact loans.outside ⟨188, by rw [Linked.length]; decide⟩
  obtain ⟨first, call, loader, n, target, next, sp, running, value, memory⟩ :=
    receive_native_segment image mapped slide pc live away process abi received
  let u := completedReceive base exports process s abi received
  let v := atFailure base exports process s abi received
  have loaded : Loaded Linked.words base u.mem := memory.symm ▸ loans.image
  have sign := receive_sign_step (s := u) loaded running
    (next ▸ loans.outside receiveSignSlot) next
  have error : (u.readReg64 .x0).getLsbD 63 = true := by
    rw [show u.readReg64 .x0 = _ from value, receive_error_sign received errno failed]
  have location : u.pc + 80 = base + 836 := by
    rw [show u.pc = _ from next]
    simp [receiveSignSlot, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  rw [if_pos error, location] at sign
  have permits : IdleLoans base stop v.mem v.sp (v.readReg64 (.gpr 21)) := loans
  obtain ⟨second, tail, invoke, pointer, named, done, k, count, bytes, ok, stack⟩ :=
    error_to_return (s := v) permits imports slide rfl running aligned errorABI process readable
  have read : v.mem.read32 process.errnoAddress = errno.toBitVec :=
    failed_receive_errno process s received errno failed
  rw [read] at bytes
  exact ⟨first, second, tail, call, loader, target, sign.append invoke, pointer, named, done, n, k,
    count, bytes, ok, stack⟩

end Discv5.ShellReceive.MacOS.ARM64
