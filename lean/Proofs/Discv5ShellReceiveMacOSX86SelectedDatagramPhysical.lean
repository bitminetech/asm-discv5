import Proofs.Discv5ShellReceiveMacOSX86SelectedSocketPhysical
import Proofs.Discv5ShellReceiveMacOSX86DatagramPhysical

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

open Discv5.ShellReceive (Event)
open Discv5.ShellReceive.X86_64.Linux (EventImage)

open Discv5.ShellReceive (received)

open Discv5.Zero.X86_64 (Grants)

theorem Execution.selected_datagram_physical {g : Grants} {owners : Val → Option Nat} {timer : Bool}
    (h : Execution s exports api c tr actions t)
    (e : RetryLoans s exports p api rights req table q)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (f : Fallback c due q)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s)
    (alloc : Allocation s p q owners)
    (heap : BitmapArea watch s p alloc.ptr (socketWord s) q.fd.toBitVec)
    (outcome : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timer))
    (room : NestedArea s)
    (receive : NativeVolatile) (reply : NativeReceive req)
    (ep : Sender.Layout s g) (native : NativeCopy reply) (child : ChildArea watch s)
    (sep : SocketEventApart s) (payload : ReceiveArea watch s p)
    (tailSpace : TailClear watch s.regs.rdx reply.value.toNat) (idle : IdleArea watch s) :
    let event := received .macos req reply.reply
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      f.reg.timer.Due due ∧ f.reg.timer.ActivationValid c.value.toNat ∧
      Disarmed f.old table q due ∧ Owns table req.socket ∧
      alloc.Restored f.old table req ∧ Completion req (waitPlan s c) c.value.toNat event ∧
      Restored s v ∧ EventImage s v event ∧
      (guardTrace s ++ ys).length ≤ 283 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v (((pollChecks s p f.old q f.abi.poll f.opened f.result f.output ++
            selectChecks s p f.old q f.choice alloc.abi alloc.ptr (socketWord s) outcome) ++
            heapReleaseChecks s p f.old q alloc.ptr alloc.free f.abi.release) ++
            datagramChecks s p receive f.abi.lookup reply) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        v := by
  obtain ⟨u,v,ys,events,d,guardRun,armed,kept,time,valid,free,owned,lifetime,point,_,loaded,len,cert,path⟩ :=
    h.selected_socket_physical e layout last mode f init area handler socket alloc heap outcome room
  have entry := datagram_entry e.entry point
  have grants := sender_grants point.toContext point.site e.entry.start.setup.receive e.entry.start.layout
    ep receive reply native
  obtain ⟨tail,more,z,n,steps,restored,img⟩ :=
    datagram_path entry point.toContext e.entry.layout e.entry.start.setup.receive sep loaded
      area socket payload child idle receive f.abi.lookup reply tailSpace grants.native grants.child
  have total := path.append steps.run
  rw [List.append_assoc] at total
  exact ⟨u,z,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,free,owned,lifetime,
    .selectedSocket due mode reply.reply reply.accepted,restored,img,
    by rw [← List.append_assoc,List.length_append];omega,cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
