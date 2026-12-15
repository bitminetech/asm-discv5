import Proofs.Discv5ShellReceiveMacOSX86SelectedSocketPhysical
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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve)
variable {req : ReceiveRequest} {rights : Clock.Rights} {due : Nat} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration c.value.toNat due}
    {poll : PairPollResult due c.value.toNat}

variable {tr : Trace}

open Discv5.ShellReceive.MacOSQueue (Ownership)


open Discv5.ShellReceive (Event)

def AtSelectedReceive (watch : Val → Prop) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply)
    (l : Loader) (tr : Trace) (p : ProcessView) (req : ReceiveRequest) (table : DescriptorTable)
    (q : Queue) (due : Nat) (f : Fallback c due q) (owners : Val → Option Nat)
    (alloc : Allocation s p q owners) (timer : Bool)
    (outcome : SelectOutput (SelectCompletion.socket (due := due)
      (origin := c.value.toNat) timer)) : Prop :=
  let k := ((l.polled s exports).selected s exports).heapReleased s exports
  ∃ u v ys events tail native, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
    Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
    f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
    Disarmed f.old table q due ∧ Owns table req.socket ∧
    alloc.Restored f.old table req ∧ At s exports v 741 ∧ v.regs.r13 = 0 ∧ LoadedAt s v exports k ∧
    (guardTrace s ++ ys).length ≤ 205 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
        (changeBytes k.writes v) ((pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
          selectChecks s p f.old q f.choice alloc.abi alloc.ptr (socketWord s) outcome) ++
          heapReleaseChecks s p f.old q alloc.ptr alloc.free f.abi.release) ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
      (changeBytes k.writes v) ∧
    (guardTrace s ++ ys ++ tail).length ≤ 219 ∧ native.rip = exports Service.receive.symbol ∧
    request .receive native = receiveArg s req ∧
    native.mem.readSize .d (sp s+144) = BitVec.ofNat 64 req.addressCapacity ∧
    Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys ++ tail)
      (events ++ k.events s receiveImport) native ∧
    (∀ o ∈ tail, SafeAccess watch o) ∧
    (∀ e ∈ k.events s receiveImport, SafeBoundary watch s.rip e)

theorem Execution.selected_receiving_physical {owners : Val → Option Nat} {timer : Bool}
    (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (alloc : Allocation s p q owners)
    (heap : BitmapArea watch s p alloc.ptr (socketWord s) q.fd.toBitVec)
    (outcome : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timer))
    (room : NestedArea s) (receive : NativeVolatile) :
    AtSelectedReceive watch s exports api c l tr p req table q due f owners alloc timer outcome := by
  obtain ⟨u,v,ys,events,d,guardRun,armed,kept,time,valid,free,owned,lifetime,point,clear,loaded,len,cert,path⟩ :=
    h.selected_socket_physical e layout last mode f init area handler socket alloc heap outcome room
  have entry := datagram_entry e.entry point
  obtain ⟨tail,native,n,enter,reqArg,size,_,run,tailSafe,bindSafe,_⟩ :=
    receive_arrival entry point.toContext e.entry.layout loaded area socket receive
  exact ⟨u,v,ys,events,tail,native,d,guardRun,armed,kept,time,valid,free,owned,lifetime,point,clear,loaded,len,cert,
    path,by rw [List.length_append];omega,enter,reqArg,size,path.append run,tailSafe,bindSafe⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
