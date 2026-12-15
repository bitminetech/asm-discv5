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

theorem deliver_pair (g : Loans i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api c trace actions t) (last : ExternalPC i.s.rip t.rip)
    (mode : waitPlan i.s c = .timer due)
    (r : Receipt i c due) (poll : PairPollResult due c.value.toNat)
    (out : PairOutput poll) (terminal : Terminal poll) (udp : Datagram i.req)
    (tailSpace : TailClear watch i.s.regs.rdx udp.reply.value.toNat) :
    Delivery watch (i := i) (c := c) (.pair due mode r poll out terminal udp) l trace := by
  have idle (p : PairPollResult due c.value.toNat) (res : PairOutput p) (ok : Terminal p)
      (event : Event) (done : IdleResult p event) :
      Delivery watch (i := i) (c := c) (.pair due mode r p res ok udp) l trace := by
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.idle_physical g.entry g.targets load.layout last mode i.old r.abi g.set.toCleanupTargets
        r.valid r.loc r.fresh g.socket r.result r.ok res done load.idle
        load.initial load.area load.handler load.socket
    refine ⟨event,?_,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),?_,path⟩
    · cases done <;> rfl
    · cases done <;> exact cert
  cases poll with
  | pending | canceled => cases out.low
  | unreliableQueue => cases terminal
  | error err ok => exact idle _ out terminal _ (.error err ok)
  | elapsed tick ordered activated => exact idle _ out terminal _ (.elapsed tick ordered activated)
  | socket flags queue ready =>
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.datagram_physical g.entry g.targets load.layout last mode i.old r.abi g.set.toCleanupTargets
        r.valid r.loc r.fresh g.socket r.result r.ok out
        udp.abi udp.reply g.sender udp.copy load.child load.apart load.payload tailSpace load.idle
        load.initial load.area load.handler load.socket
    exact ⟨received .macos i.req udp.reply.reply,rfl,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),cert,path⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
