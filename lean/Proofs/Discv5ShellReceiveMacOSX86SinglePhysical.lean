import Proofs.Discv5ShellReceiveMacOSX86SingleTail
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


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

open Discv5.ShellReceive (Event ReceiveRequest received)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
variable {req : ReceiveRequest}

open Discv5.Zero.X86_64 (Grants)
variable {rights : Clock.Rights} {tr : Trace} {poll : SocketPoll (waitPlan s c)}
    {out : PollOutput}

theorem Execution.single_physical {g : Grants}
    (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req)
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip)
    (init : InitialLoader s exports l) (area : LoadArea watch s p) (socket : SocketArea watch s)
    (select : NoTimer (waitPlan s c)) (wait : NativeVolatile) (native : out.Matches poll)
    (receive lookup : NativeVolatile) (reply : NativeReceive req)
    (ep : Sender.Layout s g) (child : ChildArea watch s)
    (sep : SocketEventApart s) (payload : ReceiveArea watch s p)
    (tailSpace : TailClear watch s.regs.rdx reply.value.toNat) (idle : IdleArea watch s)
    (copy : ∀ flags nz, poll = .ready flags nz → NativeCopy reply) :
    ∃ u v event ys events, Decision s exports c u ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) ∧
      poll.finish req reply.reply = .returned event ∧
      Completion req (waitPlan s c) c.value.toNat event ∧
      (event = .idle 0 → Expiry intelScale (deadlineValue s).toNat c.value.toNat c.value.toNat) ∧
      Restored s v ∧ EventImage s v event ∧
      (guardTrace s ++ ys).length ≤ 102 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
        (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events v
        ([singleCheck s p (waitPlan s c) wait out] ++ singleTailChecks s p poll receive lookup reply) ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s ++ ys) events v := by
  obtain ⟨u,_,_,d,_,loaded,entry⟩ := h.loaded_guard e layout last init
  obtain ⟨v,call,r,hv,pc,zero,mem,response,stage⟩ :=
    single_poll_stage d e.layout e.start.setup select loaded area socket wait native
  obtain ⟨ys,events,bound,cert,path⟩ := stage.attach entry
  obtain ⟨tail,more,z,event,n,steps,restored,img,finish⟩ :=
    single_tail hv pc zero response mem e.layout e.start.setup.receive sep stage.loaded area socket
      payload child idle receive lookup reply tailSpace e.start.layout ep copy
  have total := path.append steps.run
  rw [List.append_assoc] at total
  have done : Completion req (waitPlan s c) c.value.toNat event :=
    SocketPoll.refines req reply.reply reply.accepted poll finish
  refine ⟨u,z,event,ys ++ tail,events ++ more,d,entry,finish,done,?_,restored,img,
    by simp only [List.length_append];have := guard_bound s;omega,cert.join steps,total⟩
  intro zero
  subst event
  exact zero_idle_has_clock_evidence (Nat.le_refl _) done

end Timer

end Discv5.ShellReceive.MacOS.X86_64
