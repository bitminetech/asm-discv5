import Proofs.Discv5ShellReceiveMacOSX86DeliverPair
import Proofs.Discv5ShellReceiveMacOSX86DeliverSelected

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

theorem deliver (g : Loans i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api c trace actions t) (last : ExternalPC i.s.rip t.rip)
    (r : Response i c) (heap : r.space watch) : Delivery watch r l trace := by
  cases r with
  | single mode poll out valid wait lookup udp =>
    obtain ⟨u,v,event,ys,events,d,guardRun,finish,_,_,frame,img,len,cert,path⟩ :=
      h.single_physical g.entry load.layout last load.initial load.area load.socket
        mode wait valid udp.abi lookup udp.reply g.sender load.child load.apart load.payload heap load.idle
        (fun _ _ _ => udp.copy)
    exact ⟨event,finish,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),cert,path⟩
  | noQueue _ mode abi output failed =>
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.allocation_failure_physical g.entry load.layout last mode i.old abi failed i.table
        (UInt64.ofBitVec (i.s.mem.readSize .q (i.process.thread+8))) load.idle load.initial load.area
    exact ⟨nativeIdle output.errno,rfl,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),cert,path⟩
  | registration _ mode q abi reg out err failed =>
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.registration_failure_physical g.entry g.targets load.layout last mode i.old abi
        g.set.toCleanupTargets q.valid q.loc q.fresh g.socket out failed load.idle load.initial
        load.area load.handler
    exact ⟨nativeIdle err,rfl,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),cert,path⟩
  | pair _ mode r poll out ok udp => exact deliver_pair g load h last mode r poll out ok udp heap
  | noSet _ mode r err ok =>
    obtain ⟨u,v,ys,events,d,guardRun,_,_,_,_,_,_,_,_,_,frame,img,len,cert,path⟩ :=
      h.no_set_physical (r.loans g) load.layout last mode r.fallback load.initial load.area load.handler load.socket
        err ok i.owners load.idle
    exact ⟨nativeIdle err,rfl,u,v,ys,events,d,guardRun,frame,img,Nat.le_trans len (by decide),cert,path⟩
  | selected _ mode r a result out udp =>
    exact deliver_selected g load h last mode r a result out udp heap.1 heap.2

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
