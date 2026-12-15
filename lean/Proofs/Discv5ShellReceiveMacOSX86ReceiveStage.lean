import Proofs.Discv5ShellReceiveMacOSX86ReceiveFrameStage

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (ReceiveRequest)
variable {req : ReceiveRequest}

def receiveCheck (s : Cpu) (p : ProcessView) (abi : NativeVolatile) (reply : NativeReceive req) : Contract :=
  expects .receive (receiveArg s req) (sp s-8) (s.rip+788) abi
    (fun dest result => dest.mem.readSize .d (sp s+144) = BitVec.ofNat 64 req.addressCapacity ∧
      Binding.SameReply result (receiveReturn p dest reply))

theorem receive_stage (e : DatagramEntry s u p exports req) (h : Context s exports u) (a : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea s p) (socket : SocketArea s)
    (output : ReceiveArea s p) (abi : NativeVolatile) (reply : NativeReceive req) :
    let v := datagramCall u
    let t := completedReceive exports p v abi reply
    Stage s exports u t l (l.advance s exports receiveImport) 14 [receiveCheck s p abi reply] := by
  let v := datagramCall u
  obtain ⟨xs,dest,n,_,args,len,mem,run,back⟩ := receive_arrival e h a current area socket abi
  have lead := datagram_stage e h.stack h.socket current area socket
  obtain ⟨_,_,call⟩ := receive_call e h a abi (receiveReturn p (atReceive exports v) reply)
  have logical : request .receive (atReceive exports v) = receiveArg s req := call.call.arguments
  have loaded := loaded_receive lead.loaded area output logical call.call.memory e.size reply abi
  have effect := receive_overlay reply e.size logical args mem loaded.support area output.data
  refine ⟨rfl,loaded,xs,_,n,.call ?_ run ⟨args,_,rfl,len,effect⟩ (back _)⟩
  unfold Loader.events Binding.events
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
