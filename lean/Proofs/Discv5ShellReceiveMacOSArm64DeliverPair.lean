import Proofs.Discv5ShellReceiveMacOSArm64Delivered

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

open Discv5.ShellReceive (received)
variable {trace : Trace} {actions : List Action}

theorem deliver_pair (g : Grants i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api samples trace actions t) (last : ExternalPC i.s.pc t.pc)
    (mode : samples.wait i.s = .timer due)
    (r : TimerReceipt i samples due) (poll : PairPollResult due samples.origin)
    (out : PairOutput poll) (terminal : Terminal poll) (udp : Datagram i.req)
    (tailSpace : TailClear watch (i.s.readReg64 .x2) udp.reply.value.toNat) :
    Delivery watch (i := i) (samples := samples) (.pair due mode r poll out terminal udp) l trace := by
  have idle (p : PairPollResult due samples.origin) (res : PairOutput p) (ok : Terminal p)
      (event : Event) (done : IdleResult p event) :
      Delivery watch (i := i) (samples := samples) (.pair due mode r p res ok udp) l trace := by
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,_,_,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.idle_physical g.entry load.layout last load.initial mode r.layout g.frame g.buffers
        g.apart r.fresh g.socket i.old r.abi r.valid r.result r.receipt r.wait res done load.idle
        load.area load.handler load.socket
    refine ⟨event,?_,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,?_,path⟩
    · cases done <;> rfl
    · cases done <;> exact cert
  cases poll with
  | pending | canceled => cases out.low
  | unreliableQueue => cases terminal
  | error err ok => exact idle _ out terminal _ (.error err ok)
  | elapsed tick ordered activated => exact idle _ out terminal _ (.elapsed tick ordered activated)
  | socket flags queue ready =>
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,_,_,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.datagram_physical g.entry load.layout last load.initial mode r.layout g.frame g.buffers
        g.apart r.fresh g.socket i.old r.abi r.valid r.result r.receipt r.wait out
        udp.abi udp.reply g.endpoint udp.copy load.child load.payload tailSpace load.idle
        load.area load.handler load.socket
    exact ⟨received .macos i.req udp.reply.reply,rfl,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,cert,path⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
