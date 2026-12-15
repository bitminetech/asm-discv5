import Proofs.Discv5ShellReceiveMacOSX86DatagramStage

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
open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)

def receiveSite : Site 783 .receive :=
  ⟨receiveImport,List.getElem_mem (by decide : 16 < intelImages.length),rfl,rfl,rfl,
    by decide +kernel,153,by decide +kernel⟩

def receiveArg (s : Cpu) (req : ReceiveRequest) : NativeRequest :=
  .datagram req.socket.descriptor.toUInt32 (s.regs.rdx+56) req.capacity 128 (sp s+16) (sp s+144)

theorem datagram_bx (live : u.ms = none) : (datagramCall u).regs.rbx = u.regs.rbx := by
  simp only [datagramCall,prepareDatagram,List.foldl_cons,List.foldl_nil]
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.writeOperand,wellFormed2,Operand.isMem,Regs.set,atStack]

theorem receive_call {req : ReceiveRequest} (e : DatagramEntry s u p exports req)
    (h : Context s exports u) (a : Layout s p) (abi : NativeVolatile) (reply : Return) :
    let v := datagramCall u
    let dest := atReceive exports v
    At s exports v 783 ∧ dest.mem.readSize .d (sp s+144) = BitVec.ofNat 64 req.addressCapacity ∧
      Invocation s exports receiveSite v (receiveArg s req) abi reply
        (path receiveSite v) (resume dest abi reply) := by
  obtain ⟨_,_,_,pc,live,stack,event,df,loans,args,_⟩ := receive_arguments_at_entry e
  have fd : (datagramCall u).mem.readSize .q (datagramCall u).regs.rbx =
      s.mem.readSize .q s.regs.rdi := by
    rw [datagram_bx h.live,← h.descriptor]
    have mem : (datagramCall u).mem = datagramLength u := (receive_arguments u e.live).2.1
    rw [mem]
    exact read_word_unchanged _ fun i hi => writeN_outside _ _ _ _ _ (e.loans.socket i hi)
  have point : At s exports (datagramCall u) 783 :=
    ⟨⟨live,df.trans h.forward,loans.stable,stack.trans h.stack,
      (datagram_bx h.live).trans h.socket,event,fd⟩,pc⟩
  have pos : u.regs.rsp = sp s := h.stack
  unfold ReceiveArguments at args
  rw [pos] at args
  have arg := args.1
  rw [receive_request_at_export exports _ pc live loans.target] at arg
  exact ⟨point,args.2,enter point a receiveSite _ arg,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
