import Proofs.Discv5ShellReceiveMacOSX86TransferredPath
import Proofs.Discv5ShellReceiveMacOSX86FailedReceiveResult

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


open Discv5.ShellReceive (ReceiveRequest received Datagram packetCapacity eventCapacity)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.X86_64 (readEndpoint)
open Discv5.ShellReceive.X86_64.Linux (EventImage PayloadBytes)
open Discv5.Zero.X86_64 (Grants)
variable {req : ReceiveRequest}

def datagramChecks (s : Cpu) (p : ProcessView) (abi lookup : NativeVolatile) (reply : NativeReceive req) :=
  [receiveCheck s p abi reply, match reply.reply with
    | .failed .. => lookupCheck s p 866 lookup
    | _ => endpointCheck s]

theorem datagram_path {g : Grants} (e : DatagramEntry s u p exports req)
    (h : Context s exports u) (a : Layout s p) (b : ReceiveSpace s p) (sep : SocketEventApart s)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (output : ReceiveArea watch s p) (child : ChildArea watch s) (idle : IdleArea watch s)
    (abi lookup : NativeVolatile) (reply : NativeReceive req)
    (tailSpace : TailClear watch s.regs.rdx reply.value.toNat)
    (sender : SenderReceipt (atReceive exports (datagramCall u)) reply)
    (entry : ∀ packet, reply.reply = .transferred packet → Discv5.ShellEndpoint.X86_64.Entry .macos g
      (senderChild (completedReceive exports p (datagramCall u) abi reply))) :
    ∃ xs events out, xs.length ≤ 78 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) xs events out
        (datagramChecks s p abi lookup reply) ∧
      Restored s out ∧ EventImage s out (received .macos req reply.reply) := by
  cases result : reply.reply with
  | failed err writes =>
    obtain ⟨out,stage,back,_,img⟩ := failed_receive_result e h a b sep current area
      socket output idle abi lookup reply result
    obtain ⟨xs,es,n,cert⟩ := stage.path
    refine ⟨xs,es,_,by omega,?_,back,?_⟩
    · simp only [datagramChecks,result];exact cert
    · rw [← result];exact img
  | transferred packet =>
    obtain ⟨xs,es,out,n,cert,back,img⟩ := transferred_path e h a b sep current
      area socket output child idle abi reply tailSpace packet result sender (entry packet result)
    refine ⟨xs,es,out,n,?_,back,?_⟩
    · simp only [datagramChecks,result];exact cert
    · rw [← result];exact img
  | oversized packet =>
    have valid := reply.accepted
    rw [result] at valid
    have impossible : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1
    cases impossible

end Timer

end Discv5.ShellReceive.MacOS.X86_64
