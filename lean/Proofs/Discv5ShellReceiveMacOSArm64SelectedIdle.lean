import Proofs.Discv5ShellReceiveMacOSArm64ThroughSelect

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


open Discv5.ShellReceive (Event)
variable {table : DescriptorTable}

def SelectedIdle (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (req : ReceiveRequest) (p : Address) (f : Fallback samples due q)
    (r : SelectCompletion due samples.origin) (out : SelectOutput r) (trace : Trace) (t : State) :=
  ∃ front tail v, trace.timed = front ++ tail ∧
    ThroughSelect s api exports process req p f r out ⟨trace.start,front⟩ v ∧
    IdleAfterSelect (context s exports process) v f.old q p f.abi.lookup f.free f.abi.release tail t

theorem timer_selected_idle (e : SelectLoans s api exports process req table q p)
    (armed : samples.wait s = .timer due) (f : Fallback samples due q)
    (r : SelectCompletion due samples.origin) (out : SelectOutput r) (event : Event)
    (finish : SelectIdle r event) :
    ∃ tr t, SelectedIdle s api exports process req p f r out tr t ∧ tr.length ≤ 247 ∧
      ReturnedFrame s t ∧ EventImage t.mem (s.readReg64 .x2) event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧ Disarmed f.old table q due ∧
      Owns table req.socket := by
  obtain ⟨start,v,run,n,saved,active,space,route,clear,resource,retained⟩ :=
    through_select e armed f r out
  obtain ⟨tail,t,path,k,restored,image⟩ := idle_selected e.entry.area active space e.entry.wait.event
    clear finish route f.abi.lookup f.free f.abi.release
  have done := finish.completion armed req
  refine ⟨⟨start.start,start.timed ++ tail⟩,t,⟨start.timed,tail,v,rfl,run,path⟩,?_,
    Now.restored_entry saved restored,image,done,?_,resource,retained,
    ⟨.exitPoll ..,detached f.old e.fresh⟩,e.owner⟩
  · simp only [Trace.length,List.length_append] at *
    omega
  · intro empty
    subst event
    exact zero_idle_has_clock_evidence samples.ordered done

end Timer

end Discv5.ShellReceive.MacOS.ARM64
