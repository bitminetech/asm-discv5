import Proofs.Discv5ShellReceiveMacOSArm64DeliverPair
import Proofs.Discv5ShellReceiveMacOSArm64DeliverSelected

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

theorem deliver (g : Grants i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api samples trace actions t) (last : ExternalPC i.s.pc t.pc)
    (r : Response i samples) (heap : r.space watch) : Delivery watch r l trace := by
  cases r with
  | single mode poll out valid wait lookup udp =>
    obtain ⟨w,dest,j,checks,z,event,ys,more,pre,choice,finish,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.single_physical g.entry.wait load.layout last load.initial load.area load.socket
        g.buffers mode g.entry.tls wait valid udp.abi lookup udp.reply g.endpoint load.child
        load.payload heap load.idle (fun _ => udp.copy)
    exact ⟨event,finish,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,cert,path⟩
  | noQueue _ mode abi output failed =>
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.allocation_failure_physical g.entry load.layout last load.initial mode i.old abi failed i.req i.table
        (UInt64.ofBitVec (i.s.mem.read64 (i.process.thread+8))) load.idle load.area
    exact ⟨nativeIdle output.errno,rfl,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,cert,path⟩
  | registration _ mode q reg out err failed =>
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,_,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.registration_failure_physical g.entry load.layout last load.initial mode q.layout g.frame
        q.fresh g.socket i.old q.abi q.valid out failed load.idle load.area load.handler
    exact ⟨nativeIdle err,rfl,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,cert,path⟩
  | pair _ mode r poll out ok udp => exact deliver_pair g load h last mode r poll out ok udp heap
  | noSet _ mode r err ok =>
    obtain ⟨w,dest,j,checks,z,ys,more,pre,choice,_,_,_,_,_,_,_,_,_,frame,img,len,pc,args,beginning,scaled,cert,path⟩ :=
      h.no_set_physical g.entry load.layout last load.initial mode r.layout g.frame g.buffers
        g.apart r.fresh g.socket i.old r.abi r.valid r.result r.receipt r.wait r.output
        r.choice err ok i.owners load.idle load.area load.handler load.socket
    exact ⟨nativeIdle err,rfl,w,dest,j,checks,z,ys,more,pre,choice,frame,img,Nat.le_trans len (by decide),pc,args,beginning,scaled,cert,path⟩
  | selected _ mode r a result out udp =>
    exact deliver_selected g load h last mode r a result out udp heap.1 heap.2

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
