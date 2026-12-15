import Proofs.Discv5ShellReceiveMacOSArm64SenderFinal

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

theorem transferred_path (e : DatagramEntry c.base c.stop s c.exports c.process req)
    (stack : s.sp = c.sp) (event : s.readReg64 (.gpr 21) = c.event)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (output : ReceiveArea watch c) (child : ChildArea watch c)
    (abi : ABICompletion) (reply : NativeReceive req) (tailSpace : TailClear watch c.event reply.value.toNat)
    (packet : Datagram)
    (transfer : reply.reply = .transferred packet)
    (sender : SenderReceipt c.process (datagramState s 8) reply)
    (loans : SenderLoans c.base (completedReceive c.base c.exports c.process (datagramState s 8) abi reply)) :
    ∃ xs events out, xs.length ≤ 98 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch c.base)
        (LinkedStep c.base c.stop) (Perform c.base c.exports)
        (Binding.ResolveEvent c.base l.binder c.exports) (changeBytes l.writes s) xs events out
        [receiveCheck c abi reply,endpointCheck c] ∧
      Reloaded s out ∧ EventImage out.mem c.event (received .macos req reply.reply) := by
  let v := datagramState s 8
  let r := completedReceive c.base c.exports c.process v abi reply
  have first := receive_stage e stack event current area socket output abi reply
  obtain ⟨active,rpc,val,native⟩ := receive_post e stack event abi reply
  obtain ⟨_,_,_,pc,live,sp,_,before,copy,_⟩ := receive_setup e.loans e.live e.pc
  have outside := before.idle.outside
  have away : v.pc ≠ c.stop := by
    rw [show v.pc = _ from pc]; exact outside ⟨188,by rw [Linked.length];decide⟩
  have post := transferred_copyout reply packet transfer e.size before copy
  obtain ⟨_,_,_,t,_,_,_,_,_,_,body,_,bound,next,stk,status,address,frame,preserved,len,dir⟩ :=
    native_transfer_to_endpoint abi packet transfer sender e.size rfl before.idle.image
      before.imports e.slide pc live away post.idle.image (outside receiveSignSlot)
      (fun i => outside (senderArgSlot i)) (outside LocalCall.endpoint.slot) loans
  have image : Loaded Linked.words c.base r.mem := post.idle.image
  have grant := sender_entry loans image active.live rpc (outside LocalCall.endpoint.slot)
  have sign : (r.readReg64 .x0).getLsbD 63 = false := by
    rw [show r.readReg64 .x0 = _ from val]
    exact receive_transfer_sign reply packet transfer e.size
  have endpoint := sender_endpoint_stage active rpc sign first.loaded area child output grant body bound frame
  have writable : v.mem.canWrite (s.readReg64 (.gpr 21)) eventCapacity = true := by
    change (s.mem.write32 (s.sp + 192) 128).canWrite (s.readReg64 (.gpr 21)) eventCapacity = true
    unfold Memory.write32 Memory.canWrite
    rw [patch_allPerm,patch_allPerm,patch_allPerm,patch_allPerm]
    exact e.output.writable
  have saved : OutputLoans c.base r :=
    ⟨e.output.separate,(writable_transfer c.process v reply packet transfer _ _).trans writable,
      e.output.room,e.output.aligned,post.idle.saved⟩
  have mapped := sender_loaded (r := r) rpc frame image e.output.separate
  have finish := sender_loans (r := r) rpc frame stk dir saved e.output.apart
  have spills := sender_saved (r := r) e.saved reply packet transfer e.size rpc rfl native frame
  have data := transfer_data v c.process reply packet transfer e.size (s.readReg64 (.gpr 21))
    rfl rfl rfl e.data
  have kept := payload_after_endpoint (r := r) (t := t) rpc frame
    (bytes := packet.bytes.take req.capacity) (by rw [List.length_take,e.size];exact Nat.min_le_left ..) data
  obtain ⟨tail,out,m,final,safe,restored,written⟩ :=
    sender_final endpoint.loaded area output e.saved stack (dir.trans active.event) event (stk.trans sp)
      spills mapped outside finish next preserved.1 reply tailSpace packet transfer e.size status
      (by rw [← active.event];exact address) len (by rw [← event];exact kept)
  obtain ⟨xs,events,n,cert⟩ := (first.append endpoint).path
  exact ⟨_,_,out,by rw [List.length_append];omega,cert.join (.block final.block safe),restored,written⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
