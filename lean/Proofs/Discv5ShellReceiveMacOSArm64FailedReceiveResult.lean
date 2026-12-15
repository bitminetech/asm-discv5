import Proofs.Discv5ShellReceiveMacOSArm64FailedReceiveStage
import Proofs.Discv5ShellReceiveMacOSArm64IdleResultStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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


open Discv5.ShellReceive (received validError)
variable {req : ReceiveRequest}

theorem failed_receive_result (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (output : ReceiveArea watch c) (idle : IdleArea watch c)
    (abi lookup : ABICompletion) (reply : NativeReceive req)
    {errno writes} (failed : reply.reply = .failed errno writes) :
    let k := (l.advance c receiveImport).advance c errnoImport
    ∃ out, Stage watch c s out l k 46 [receiveCheck c abi reply,lookupCheck c 209 lookup] ∧
      Reloaded s out ∧ validError .macos errno ∧
      EventImage (changeBytes k.writes out).mem c.event (received .macos req reply.reply) := by
  have stage := failed_receive_stage e stack event current area socket output idle abi lookup reply failed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,expected,valid,mem,_,_⟩ :=
    datagram_failure reply e.loans e.live e.pc e.slide e.fd e.size e.addressSize abi lookup failed
  have restored := failure_reloaded e.live e.saved reply failed c.base c.exports abi lookup mem
  refine ⟨_,stage,restored,valid,?_⟩
  rw [expected]
  apply idle_code_edits _ stage.loaded idle
  have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [mem,code,event]
  exact idle_image _ _ _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
