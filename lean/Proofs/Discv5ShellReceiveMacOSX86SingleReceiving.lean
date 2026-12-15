import Proofs.Discv5ShellReceiveMacOSX86SingleCut
import Proofs.Discv5ShellReceiveMacOSX86ReceivingPhysical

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
variable {rights : Clock.Rights} {tr : Trace} {poll : SocketPoll (waitPlan s c)}
    {out : PollOutput}

def AtSingleReceive (watch : Val → Prop) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply) (l : Loader)
    (tr : Trace) (p : ProcessView) (req : ReceiveRequest) (wait : NativeVolatile)
    (out : PollOutput) : Prop :=
  let k := l.advance s exports pollImport
  ∃ u v ys events tail dest, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
    At s exports v 741 ∧ v.regs.r13 = 0 ∧
    (guardTrace s ++ ys ++ tail).length ≤ 38 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
        (changeBytes k.writes v) [singleCheck s p (waitPlan s c) wait out] ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
      (changeBytes k.writes v) ∧
    dest.rip = exports Service.receive.symbol ∧
    request .receive dest = receiveArg s req ∧
    dest.mem.readSize .d (sp s+144) = BitVec.ofNat 64 req.addressCapacity ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys ++ tail)
      (events ++ k.events s receiveImport) dest ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ k.events s receiveImport, SafeBoundary watch s.rip e)

theorem Execution.single_receiving_physical
    (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (init : InitialLoader s exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (select : NoTimer (waitPlan s c)) (wait : NativeVolatile) (native : out.Matches poll)
    (ready : pollTarget s.rip poll = s.rip + 741) (receive : NativeVolatile) :
    AtSingleReceive watch s exports api c l tr p req wait out := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨v,call,r,hv,pc,zero,mem,response,stage⟩ :=
    single_poll_stage d e.layout e.start.setup select loaded area socket wait native
  obtain ⟨ys,events,bound,cert,path⟩ := stage.attach entry
  have point : At s exports v 741 := ⟨hv,pc.trans ready⟩
  obtain ⟨tail,dst,n,enter,arg,size,_,run,tailSafe,bindSafe,_⟩ :=
    receive_arrival (datagram_entry e point) hv e.layout stage.loaded area socket receive
  exact ⟨u,v,ys,events,tail,dst,d,entry,point,zero,
    by simp only [List.length_append];have := guard_bound s;omega,cert,path,
    enter,arg,size,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
