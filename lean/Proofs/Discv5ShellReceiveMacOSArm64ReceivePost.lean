import Proofs.Discv5ShellReceiveMacOSArm64DatagramErrorStage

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

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


variable {req : ReceiveRequest}

theorem receive_post (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (abi : ABICompletion) (reply : NativeReceive req) :
    let v := datagramState s 8
    let t := completedReceive c.base c.exports c.process v abi reply
    Active c t ∧ t.pc = sitePC c.base 189 ∧
      t.readReg64 .x0 = (receiveReturn c.process v reply).value ∧
      t.mem = (receiveReturn c.process v reply).memory := by
  let v := datagramState s 8
  obtain ⟨h,_,_,call⟩ := receive_call e stack event abi (receiveReturn c.process v reply)
  obtain ⟨_,_,_,post⟩ := h.invoke call.start receiveSite abi (receiveReturn c.process v reply)
  obtain ⟨_,_,_,_,_,_,_,_,copy,_⟩ := receive_setup e.loans e.live e.pc
  refine ⟨h.post post ?_,post.pc,post.value,post.memory⟩
  cases outcome : reply.reply with
  | failed err writes => exact failed_copyout reply outcome h.loans copy
  | transferred packet => exact transferred_copyout reply packet outcome e.size h.loans copy
  | oversized packet =>
    have valid := reply.accepted
    rw [outcome] at valid
    have impossible : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1
    cases impossible

end Timer

end Discv5.ShellReceive.MacOS.ARM64
