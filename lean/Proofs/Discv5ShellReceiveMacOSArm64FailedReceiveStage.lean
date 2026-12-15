import Proofs.Discv5ShellReceiveMacOSArm64ReceiveSignStage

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


variable {req : ReceiveRequest}

theorem failed_receive_stage (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (output : ReceiveArea watch c) (idle : IdleArea watch c)
    (abi lookup : ABICompletion) (reply : NativeReceive req)
    {errno writes} (failed : reply.reply = .failed errno writes) :
    let v := datagramState s 8
    let z := atFailure c.base c.exports c.process v abi reply
    let out := returnedError c.base c.exports z lookup c.process
    Stage watch c s out l ((l.advance c receiveImport).advance c errnoImport)
      46 [receiveCheck c abi reply,lookupCheck c 209 lookup] := by
  let v := datagramState s 8
  let u := completedReceive c.base c.exports c.process v abi reply
  have first := receive_stage e stack event current area socket output abi reply
  obtain ⟨h,pc,val,_⟩ := receive_post e stack event abi reply
  have error : (u.readReg64 .x0).getLsbD 63 = true := by
    rw [show u.readReg64 .x0 = _ from val]
    exact receive_error_sign reply errno failed
  have sign := receive_sign_stage h pc first.loaded area
  change ((completedReceive c.base c.exports c.process (datagramState s 8) abi reply).readReg64 .x0).getLsbD 63 = true at error
  simp only [error,if_true] at sign
  have last := error_to_return_stage sign.1 rfl sign.2.loaded area idle lookup
  exact (first.append sign.2).append last

end Timer

end Discv5.ShellReceive.MacOS.ARM64
