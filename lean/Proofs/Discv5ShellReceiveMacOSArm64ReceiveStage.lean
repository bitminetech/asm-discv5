import Proofs.Discv5ShellReceiveMacOSArm64ReceiveFrameStage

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

def receiveCheck (c : Context) (abi : ABICompletion) (reply : NativeReceive req) : Contract :=
  expects (.common .receive) (receiveArg c req) c.sp (sitePC c.base 189) abi
    (fun dest result => dest.mem.read32 (c.sp+192) = BitVec.ofNat 32 req.addressCapacity ∧
      result = receiveReturn c.process dest reply)

theorem receive_stage (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (output : ReceiveArea watch c) (abi : ABICompletion) (reply : NativeReceive req) :
    let v := datagramState s 8
    let t := completedReceive c.base c.exports c.process v abi reply
    Stage watch c s t l (l.advance c receiveImport) 20 [receiveCheck c abi reply] := by
  let v := datagramState s 8
  obtain ⟨xs,dest,n,_,args,len,mem,run,safe,_,back⟩ := receive_arrival e stack event current area socket abi
  have lead := datagram_stage e stack current area socket
  obtain ⟨_,_,_,call⟩ := receive_call e stack event abi (receiveReturn c.process v reply)
  have logical : request (.common .receive) v = receiveArg c req := call.run.args.symm.trans call.args
  have loaded := loaded_receive lead.loaded area output logical e.size reply abi
  have effect := receive_overlay reply e.size logical args mem loaded.support area output.data
  refine ⟨rfl,loaded,xs,_,n,⟨.call ?_ run ⟨args,_,rfl,len,effect⟩ (back _),safe,service_events (site := receiveSite) area.routes⟩⟩
  unfold Loader.events Binding.events
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
