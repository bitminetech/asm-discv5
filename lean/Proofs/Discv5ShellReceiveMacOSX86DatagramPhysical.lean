import Proofs.Discv5ShellReceiveMacOSX86DatagramPath
import Proofs.Discv5ShellReceiveMacOSX86SocketPhysical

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

theorem Execution.datagram_physical {g : Grants} {x y : BitVec 16} {ready : x ≠ 0}
    (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (targets : Targets s)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI) (back : CleanupTargets s)
    (opened : r.opened q) (loc : Location s p q) (fresh : Fresh table q)
    (owner : Owns table req.socket) (result : RegisterOutput reg)
    (ok : reg.copyout = some (registrationReceipt 0)) (out : PairOutput (PairPollResult.socket (due := due) (origin := c.value.toNat) x y ready))
    (receive : NativeVolatile) (reply : NativeReceive req)
    (ep : Sender.Layout s g) (native : NativeCopy reply) (child : ChildArea watch s)
    (sep : SocketEventApart s) (payload : ReceiveArea watch s p)
    (tailSpace : TailClear watch s.regs.rdx reply.value.toNat) (idle : IdleArea watch s)
    (init : InitialLoader s exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    let event := received .macos req reply.reply
    ∃ u v ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
      Disarmed old table q due ∧ Owns table req.socket ∧
      Completion req (waitPlan s c) c.value.toNat event ∧
      Restored s v ∧ EventImage s v event ∧
      (guardTrace s ++ ys).length ≤ 215 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events
          v ((pollChecks s p old q abi.poll r result out ++
            releaseChecks s p old q abi.release) ++
            datagramChecks s p receive abi.lookup reply) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events
        v := by
  obtain ⟨u,v,ys,events,d,guardRun,armed,kept,time,valid,free,owned,point,_,loaded,len,cert,path⟩ :=
    h.socket_physical e targets layout last mode old abi back opened loc fresh owner result ok out
      init area handler socket
  have entry := datagram_entry e point
  have grants := sender_grants point.toContext point.site e.start.setup.receive e.start.layout
    ep receive reply native
  obtain ⟨tail,more,z,n,steps,restored,img⟩ :=
    datagram_path entry point.toContext e.layout e.start.setup.receive sep loaded
      area socket payload child idle receive abi.lookup reply tailSpace grants.native grants.child
  have total := path.append steps.run
  rw [List.append_assoc] at total
  have nonzero : UInt16.ofBitVec x ≠ 0 := fun eq => ready (congrArg UInt16.toBitVec eq)
  exact ⟨u,z,ys ++ tail,events ++ more,d,guardRun,armed,kept,time,valid,free,owned,
    .socket _ nonzero reply.reply reply.accepted,restored,img,
    by rw [← List.append_assoc,List.length_append];omega,cert.join steps,total⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
