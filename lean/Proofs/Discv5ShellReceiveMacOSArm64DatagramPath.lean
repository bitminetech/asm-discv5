import Proofs.Discv5ShellReceiveMacOSArm64TransferredPath
import Proofs.Discv5ShellReceiveMacOSArm64FailedReceiveResult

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


open Discv5.ShellReceive (received Datagram packetCapacity eventCapacity senderCapacity)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (readEndpoint)
open Discv5.ShellNow.ARM64.System (Loaded)
variable {req : ReceiveRequest}

def datagramChecks (c : Context) (abi lookup : ABICompletion) (reply : NativeReceive req) :=
  [receiveCheck c abi reply, match reply.reply with
    | .failed .. => lookupCheck c 209 lookup
    | _ => endpointCheck c]

theorem datagram_path (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (output : ReceiveArea watch c) (child : ChildArea watch c) (idle : IdleArea watch c)
    (abi lookup : ABICompletion) (reply : NativeReceive req)
    (tailSpace : TailClear watch c.event reply.value.toNat)
    (loans : ReadyLoans c.base c.stop c.exports s c.process abi reply) :
    ∃ xs events out, xs.length ≤ 98 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch c.base)
        (LinkedStep c.base c.stop) (Perform c.base c.exports)
        (Binding.ResolveEvent c.base l.binder c.exports) (changeBytes l.writes s) xs events out
        (datagramChecks c abi lookup reply) ∧
      Reloaded s out ∧ EventImage out.mem c.event (received .macos req reply.reply) := by
  cases result : reply.reply with
  | failed err writes =>
    obtain ⟨out,stage,back,_,img⟩ := failed_receive_result loans.entry stack event current area
      socket output idle abi lookup reply result
    obtain ⟨xs,es,n,cert⟩ := stage.path
    refine ⟨xs,es,_,by omega,?_,?_,by rw [← result];exact img⟩
    · simp only [datagramChecks,result];exact cert
    · refine ByteEdits.preserve (P := Reloaded s) back ?_
      intro v prev _ _
      exact ⟨prev.live,prev.stack,prev.status,prev.x19,prev.x20,prev.x21,prev.x22,
        prev.x23,prev.x24,prev.fp,prev.link,prev.pc⟩
  | transferred packet =>
    obtain ⟨xs,es,out,n,cert,back,img⟩ := transferred_path loans.entry stack event current
      area socket output child abi reply tailSpace packet result loans.sender (loans.endpoint packet result)
    refine ⟨xs,es,out,n,?_,back,?_⟩
    · simp only [datagramChecks,result];exact cert
    · rw [← result];exact img
  | oversized packet =>
    have valid := reply.accepted
    rw [result] at valid
    have impossible : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1
    cases impossible

end Timer

end Discv5.ShellReceive.MacOS.ARM64
