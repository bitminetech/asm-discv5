import Proofs.Discv5ShellReceiveMacOSX86Delivered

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.ShellReceive (received)
variable {trace : Trace}

theorem deliver_selected (g : Loans i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api c trace actions t) (last : ExternalPC i.s.rip t.rip)
    (mode : waitPlan i.s c = .timer due)
    (r : Retry i c due) (a : Allocation i.s i.process r.q i.owners)
    (selection : SelectCompletion due c.value.toNat) (out : SelectOutput selection)
    (udp : Datagram i.req)
    (tailSpace : TailClear watch i.s.regs.rdx udp.reply.value.toNat)
    (heap : BitmapArea watch i.s i.process a.ptr (socketWord i.s) r.q.fd.toBitVec) :
    Delivery watch (i := i) (c := c) (.selected due mode r a selection out udp) l trace := by
  have idle (p : SelectCompletion due c.value.toNat) (res : SelectOutput p)
      (event : Event) (done : SelectIdleResult p event) :
      Delivery watch (i := i) (c := c) (.selected due mode r a p res udp) l trace := by
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.selected_idle_physical (r.loans g) load.layout last mode r.fallback
        load.initial load.area load.handler load.socket a heap res done load.idle load.nested
    refine ⟨event,?_,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),?_,path⟩
    · cases done <;> rfl
    · cases done <;> exact cert
  cases selection with
  | allocationError | pending | canceled => cases out.low
  | error err ok => exact idle _ out _ (.error err ok)
  | queue tick ordered activated => exact idle _ out _ (.elapsed tick ordered activated)
  | socket timer =>
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.selected_datagram_physical (r.loans g) load.layout last mode r.fallback
        load.initial load.area load.handler load.socket a heap out load.nested
        udp.abi udp.reply g.sender udp.copy load.child load.apart load.payload tailSpace load.idle
    exact ⟨received .macos i.req udp.reply.reply,rfl,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),cert,path⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
