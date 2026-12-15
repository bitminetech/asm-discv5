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

theorem deliver_selected (g : Grants i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api samples trace actions t) (last : ExternalPC i.s.pc t.pc)
    (mode : samples.wait i.s = .timer due)
    (r : Retry i samples due) (a : Allocation i r.queue)
    (selection : SelectCompletion due samples.origin) (out : SelectOutput selection)
    (udp : Datagram i.req)
    (tailSpace : TailClear watch (i.s.readReg64 .x2) udp.reply.value.toNat)
    (heap : BitmapArea watch (context i.s i.exports i.process) a.addr (readFD i.req) (timerFD r.queue)) :
    Delivery watch (i := i) (samples := samples) (.selected due mode r a selection out udp) l trace := by
  have idle (p : SelectCompletion due samples.origin) (res : SelectOutput p)
      (event : Event) (done : SelectIdle p event) :
      Delivery watch (i := i) (samples := samples) (.selected due mode r a p res udp) l trace := by
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,_,_,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.selected_idle_physical (g.select r a) load.layout last load.initial mode (r.fallback a)
        load.area load.handler load.socket heap res done load.idle load.nested load.write
    refine ⟨event,?_,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,?_,path⟩
    · cases done <;> rfl
    · cases done <;> exact cert
  cases selection with
  | allocationError | pending | canceled => cases out.low
  | error err ok => exact idle _ out _ (.error err ok)
  | queue tick ordered activated => exact idle _ out _ (.queue tick ordered activated)
  | socket timer =>
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,_,_,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.selected_datagram_physical (g.select r a) load.layout last load.initial mode (r.fallback a)
        load.area load.handler load.socket heap out load.nested load.write
        udp.abi udp.reply g.endpoint udp.copy load.child load.payload tailSpace load.idle a.separate
    exact ⟨received .macos i.req udp.reply.reply,rfl,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,cert,path⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
