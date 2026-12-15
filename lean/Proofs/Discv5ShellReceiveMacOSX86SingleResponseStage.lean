import Proofs.Discv5ShellReceiveMacOSX86SingleRouteStage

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

theorem single_response_stage {poll : SocketPoll mode} (h : At s exports u 686)
    (point : At s exports (singlePollCall u) 719) (a : Layout s p) (space : PollSpace s p)
    (response : PollResponse poll p u.regs.rsp (pollAt exports u) r) (abi : NativeVolatile)
    (current : LoadedAt s (afterPoll exports u abi r) exports l) (area : LoadArea watch s p) :
    let v := pollBranch (afterPoll exports u abi r)
    Context s exports v ∧ v.rip = pollTarget s.rip poll ∧ v.regs.r13 = 0 ∧ v.mem = r.memory ∧
      Stage watch s exports (afterPoll exports u abi r) v l l 4 [] := by
  have b := space.receive
  have loans := point.loans a singleSite
  obtain ⟨_,_,_,post,target,mem⟩ :=
    poll_response_segment abi h.toContext space.call.outside loans response
      (by rw [h.stack];exact space.native) b.landing b.idle
  have state := post_context h.toContext post loans response mem space.socket
  have enter := enter point a singleSite _ rfl
  have frame : Preserves s p (singlePollCall u).mem r.memory := by
    apply (pushed_frame s 719 _ p).trans
    intro addr m
    have free : NativePollApart p u.regs.rsp addr := by
      rw [show u.regs.rsp = sp s from h.stack]
      exact ⟨part_frame m.localFrame 158 2 (by decide),m.tls⟩
    exact (response.1 addr free).trans (congrArg (fun m : Mem => m.read addr) enter.memory)
  obtain ⟨_,v,call,_,back⟩ := invoke point a singleSite _ rfl abi r frame
  have loc : At s exports (afterPoll exports u abi r) 724 := by
    have active := back.active
    rw [call.finish] at active
    exact active
  exact ⟨state,target,post.cleared,mem,single_route_stage loc b current area⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
