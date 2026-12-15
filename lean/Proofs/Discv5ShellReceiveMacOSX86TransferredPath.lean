import Proofs.Discv5ShellReceiveMacOSX86SenderFinal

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

theorem transferred_path {g : Grants} (e : DatagramEntry s u p exports req)
    (h : Context s exports u) (a : Layout s p) (b : ReceiveSpace s p) (sep : SocketEventApart s)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (output : ReceiveArea watch s p) (child : ChildArea watch s) (idle : IdleArea watch s)
    (abi : NativeVolatile) (reply : NativeReceive req) (tailSpace : TailClear watch s.regs.rdx reply.value.toNat)
    (packet : Datagram)
    (transfer : reply.reply = .transferred packet)
    (sender : SenderReceipt (atReceive exports (datagramCall u)) reply)
    (entry : Discv5.ShellEndpoint.X86_64.Entry .macos g
      (senderChild (completedReceive exports p (datagramCall u) abi reply))) :
    ∃ xs events out, xs.length ≤ 78 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) xs events out
        [receiveCheck s p abi reply,endpointCheck s] ∧
      Restored s out ∧ EventImage s out (received .macos req reply.reply) := by
  let v := datagramCall u
  let w := completedReceive exports p v abi reply
  have first := receive_stage e h a current area socket output abi reply
  obtain ⟨point,val,_⟩ := receive_post e h a sep abi reply
  obtain ⟨_,_,_,pc,live,stack,event,df,loans,_,ptr,source,size⟩ := receive_arguments_at_entry e
  have grant := (h.receive_loans b).2
  have grant' : DeliveryLoans s v p exports :=
    ⟨loans, df.trans grant.forward, source, grant.child, grant.unsupported, grant.jump,
     by rw [show v.regs.r12 = _ from event]; exact grant.fields,
     by rw [show v.regs.r12 = _ from event]; exact grant.header,
     by rw [show v.regs.r12 = _ from event]; exact grant.packet,
     by rw [show v.regs.r12 = _ from event]; exact grant.padding⟩
  have stable := receive_transfer_stable loans live pc reply packet transfer e.size
  have away : v.rip ≠ continuation s := by rw [show v.rip = _ from pc];exact b.outside 153
  have landing : canonical (pcAt s.rip 154 + 3 + 2 + 73) = true := by
    change canonical (s.rip + 788#64 + 3 + 2 + 73) = true
    simpa only [BitVec.add_assoc,BitVec.reduceAdd] using b.landing
  obtain ⟨_,_,t,_,_,_,_,_,body,_,bound,next,stk,status,address,frame,preserved,length,base⟩ :=
    native_transfer_to_endpoint abi packet transfer sender e.size source loans.stable.image
      loans.stable.imports loans.target loans.imports pc live away stable.image
      (fun i _ _ => b.outside i) landing grant.child g entry
  have sign : w.regs.rax.msb = false := by
    rw [show w.regs.rax = _ from val]
    exact receive_transfer_sign reply packet transfer e.size
  have endpoint := sender_endpoint_stage point b sign first.loaded area child output entry body bound frame
  obtain ⟨resumed,forward⟩ := sender_frame (r := w) point.site point.live grant.child entry body frame
    point.stable (by rw [point.event];exact grant.fields)
    (by rw [point.stack];exact a.protectedArea.map (fun _ x => x.link))
  have fit : t.regs.r14 ≤ 1280 := length ▸ (transferred_fits reply packet transfer e.size).1
  have last : OutputLoans s t :=
    ⟨⟨resumed.image,resumed.saved⟩,stk.trans loans.sp,forward.trans point.forward,b.outside,
      grant.unsupported,grant.jump,b.valid,by rw [base,event];exact grant.header,
      by rw [base,event];exact grant.packet,by rw [base,event];exact grant.padding _ fit⟩
  have data : PayloadLoans v := by
    intro i hi
    have apart := grant.data i hi
    rw [e.event] at apart
    rw [show v.regs.r12 = _ from event]
    constructor <;> rw [show v.regs.rsp = _ from stack]
    · exact apart.sender
    · exact apart.length
    · exact apart.link
  have kept := transfer_payload (t := t) grant' live pc abi reply packet transfer e.size event ptr size
    data (by rw [show v.regs.r12 = _ from event];exact grant.room) frame
  obtain ⟨tail,out,m,final,safe,restored,written⟩ :=
    sender_final endpoint.loaded area output idle last next preserved.1 reply tailSpace packet transfer e.size
      status (by rw [← event];exact address) length (base.trans event) kept
  obtain ⟨xs,events,n,cert⟩ := (first.append endpoint).path
  exact ⟨_,_,out,by rw [List.length_append];omega,cert.join (.block final.block safe),restored,written⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
