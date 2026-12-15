import Proofs.Discv5ShellReceiveMacOSX86SingleIdle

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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

open Discv5.ShellReceive (Event ReceiveRequest received)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
variable {req : ReceiveRequest}

open Discv5.Zero.X86_64 (Grants)

def singleTailChecks (s : Cpu) (p : ProcessView) (poll : SocketPoll mode) (receive lookup : NativeVolatile)
    (reply : NativeReceive req) : List Contract :=
  match poll with
  | .ready .. => datagramChecks s p receive lookup reply
  | .error .. => [lookupCheck s p 866 lookup]
  | _ => []

theorem single_tail {call : Cpu} {poll : SocketPoll mode} {g : Grants}
    (h : Context s exports u) (pc : u.rip = pollTarget s.rip poll) (zero : u.regs.r13 = 0)
    (response : PollResponse poll p (sp s) call r) (mem : u.mem = r.memory)
    (a : Layout s p) (b : ReceiveSpace s p) (sep : SocketEventApart s)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (output : ReceiveArea watch s p) (child : ChildArea watch s) (idle : IdleArea watch s)
    (receive lookup : NativeVolatile) (reply : NativeReceive req)
    (tailSpace : TailClear watch s.regs.rdx reply.value.toNat)
    (layout : RequestLayout s req) (ep : Sender.Layout s g)
    (copy : ∀ flags nz, poll = .ready flags nz → NativeCopy reply) :
    ∃ xs events out event, xs.length ≤ 78 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) xs events out
        (singleTailChecks s p poll receive lookup reply) ∧
      Restored s out ∧ EventImage s out event ∧
      poll.finish req reply.reply = .returned event := by
  have spec := response.2
  cases poll with
  | pending | canceled => contradiction
  | timeout now =>
    obtain ⟨out,stage,back,img⟩ := single_timeout ⟨h,pc⟩ b zero current area idle
    obtain ⟨xs,events,n,cert⟩ := stage.path
    exact ⟨xs,events,_,.idle 0,by omega,cert,returned_edits back _,idle_code_edits img stage.loaded idle,rfl⟩
  | error errno pos =>
    have read : u.mem.readSize .d p.errnoAddress = errno.toBitVec.zeroExtend 64 := by rw [mem];exact spec.2
    obtain ⟨out,stage,back,img⟩ := single_error ⟨h,pc⟩ a b current area idle lookup errno read
    obtain ⟨xs,events,n,cert⟩ := stage.path
    exact ⟨xs,events,_,nativeIdle errno,by omega,cert,returned_edits back _,idle_code_edits img stage.loaded idle,rfl⟩
  | ready flags nz =>
    have fd : receiveFD u = req.socket.descriptor.toUInt32 := by
      rw [receiveFD,h.descriptor];exact layout.socket
    have entry : DatagramEntry s u p exports req :=
      ⟨(h.receive_loans b).1,pc,h.live,h.event,fd,layout.size,layout.addressSize⟩
    have grants := sender_grants h pc b layout ep receive reply (copy flags nz rfl)
    obtain ⟨xs,events,out,n,cert,back,img⟩ := datagram_path entry h a b sep current area socket
      output child idle receive lookup reply tailSpace grants.native grants.child
    exact ⟨xs,events,out,_,n,cert,back,img,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
