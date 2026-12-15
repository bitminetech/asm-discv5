import Proofs.Discv5ShellReceiveMacOSArm64GuardAccess

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (Loaded)
variable {s : State} {base stop : Address} {exports : String → Address}
    {i : Image (BitVec 32)}

theorem invocation_ready (member : i ∈ armImages)
    (mapped : ResolvedImports (base-Linked.base) exports s.mem)
    (aligned : (base-Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 i.callOffset) (live : s.status = .Running) :
    Binding.Ready (base-Linked.base) (exports i.symbol) i
      ((linkedProgram base).evalInst (invocationInstruction i) s) := by
  have position : s.pc + (i.trampoline - (Linked.base + BitVec.ofNat 64 i.callOffset)) =
      i.trampoline + (base - Linked.base) := by
    rw [pc,← BitVec.sub_sub,BitVec.add_assoc base,BitVec.add_comm (BitVec.ofNat 64 i.callOffset),
      BitVec.sub_add_cancel,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg]
    ac_rfl
  unfold invocationInstruction
  split <;> exact ⟨member,live,aligned,position,mapped.executable i member,mapped.pointer i member⟩

theorem invocation_trace (member : i ∈ armImages)
    (image : Loaded Linked.words base s.mem) (mapped : ResolvedImports (base-Linked.base) exports s.mem)
    (aligned : (base-Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 i.callOffset) (live : s.status = .Running) (away : s.pc ≠ stop) :
    let ins := invocationInstruction i
    let child := (linkedProgram base).evalInst ins s
    LinkedRun base stop s (observe ins s :: trampolineTrace (base-Linked.base) i)
      (atPlatform i exports child) := by
  have ready := invocation_ready member mapped aligned pc live
  obtain ⟨_,front,_⟩ := invocation_transfer member image mapped aligned pc live away
  have stub := trampoline_exact (base := base) ready.executable ready.pointer member
    ready.live aligned ready.pc
  exact Retired.append front.block (stub.block member)

theorem invocation_no_data (i : Image (BitVec 32)) (s : State) :
    observe (invocationInstruction i) s = ⟨s.pc,none,none⟩ := by
  unfold invocationInstruction
  split <;> rfl

end Discv5.ShellReceive.MacOS.ARM64
