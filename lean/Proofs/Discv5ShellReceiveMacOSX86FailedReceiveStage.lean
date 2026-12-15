import Proofs.Discv5ShellReceiveMacOSX86ReceiveSignStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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

theorem failed_receive_stage (e : DatagramEntry s u p exports req) (h : Context s exports u)
    (a : Layout s p) (b : ReceiveSpace s p) (sep : SocketEventApart s)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (output : ReceiveArea watch s p) (idle : IdleArea watch s)
    (abi lookup : NativeVolatile) (reply : NativeReceive req)
    {errno writes} (failed : reply.reply = .failed errno writes) :
    let v := datagramCall u
    let z := errorBranch s (completedReceive exports p v abi reply)
    let out := returnedError s z exports p lookup
    Stage watch s exports u out l ((l.advance s exports receiveImport).advance s exports errnoImport)
      36 [receiveCheck s p abi reply,lookupCheck s p 866 lookup] := by
  let v := datagramCall u
  let w := completedReceive exports p v abi reply
  have first := receive_stage e h a current area socket output abi reply
  obtain ⟨point,val,_⟩ := receive_post e h a sep abi reply
  have error : (completedReceive exports p (datagramCall u) abi reply).regs.rax.msb = true := by
    rw [val]
    exact receive_error_sign reply errno failed
  have sign := receive_sign_stage point b first.loaded area
  simp only [error,if_true] at sign
  have read : (errorBranch s w).mem.readSize .d p.errnoAddress = errno.toBitVec.zeroExtend 64 :=
    failed_receive_errno p (atReceive exports v) reply errno failed
  have last := error_to_return_stage sign.1 a b errno read lookup sign.2.loaded area idle
  exact (first.append sign.2).append last

end Timer

end Discv5.ShellReceive.MacOS.X86_64
