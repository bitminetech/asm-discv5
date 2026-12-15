import Proofs.Discv5ShellReceiveMacOSX86DatagramErrorStage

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


open Discv5.ShellReceive (ReceiveRequest eventCapacity)
open Discv5.Bucket.X86_64 (read_word_unchanged)
variable {req : ReceiveRequest}

def SocketEventApart (s : Cpu) :=
  ∀ i < 8, ApartBytes s.regs.rdx (s.regs.rdi + BitVec.ofNat 64 i) eventCapacity

theorem receive_post (e : DatagramEntry s u p exports req) (h : Context s exports u)
    (a : Layout s p) (sep : SocketEventApart s) (abi : NativeVolatile) (reply : NativeReceive req) :
    let v := datagramCall u
    let t := completedReceive exports p v abi reply
    At s exports t 788 ∧ t.regs.rax = (receiveReturn p (atReceive exports v) reply).value ∧
      t.mem = (receiveReturn p (atReceive exports v) reply).memory := by
  let v := datagramCall u
  let dest := atReceive exports v
  obtain ⟨point,_,call⟩ := receive_call e h a abi (receiveReturn p dest reply)
  obtain ⟨_,_,_,pc,live,_,_,_,loans,_⟩ := receive_arguments_at_entry e
  obtain ⟨next,stack,active,value,mem,bx,_,event,_,_,_,df⟩ :=
    service_return receiveSite.member receiveSite.normal (point.loans a receiveSite) abi
      (receiveReturn p dest reply)
  have stable : Stable s exports (receiveReturn p dest reply).memory := by
    cases result : reply.reply with
    | failed _ _ => exact receive_failed_stable loans.stable loans.buffers live pc loans.target reply result
    | transferred packet =>
      simp only [receiveReturn,result,ordinaryReturn,Option.elim_none]
      exact receive_transfer_stable loans live pc reply packet result e.size
    | oversized packet =>
      have valid := reply.accepted
      rw [result] at valid
      have impossible : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1
      cases impossible
  refine ⟨⟨⟨active,df.trans point.forward,?_,stack.trans point.stack,bx.trans point.socket,
    event.trans point.event,?_⟩,next.trans (receiveSite.link s)⟩,value,mem⟩
  · exact stable
  · have arg : request .receive dest = receiveArg s req := call.call.arguments
    change (receiveReturn p dest reply).memory.readSize .q _ = _
    rw [show (completedReceive exports p (datagramCall u) abi reply).regs.rbx = (datagramCall u).regs.rbx from bx]
    refine Eq.trans (read_word_unchanged _ ?_) point.descriptor
    rw [point.socket]
    intro i hi
    refine (receive_changes arg e.size reply ⟨a.socket i hi,sep i hi⟩).trans ?_
    have saved : dest.mem = pushed s 783 v.mem := call.call.memory
    rw [saved]
    exact pushed_frame s 783 v.mem p _ (a.socket i hi)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
