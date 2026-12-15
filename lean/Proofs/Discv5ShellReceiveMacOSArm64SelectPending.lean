import Proofs.Discv5ShellReceiveMacOSArm64PairPending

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


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}


def AtSelectWait (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (req : ReceiveRequest) (p : Address)
    (f : Fallback samples due q) (trace : Trace) (t : State) :=
  let c := context s exports process
  ∃ front mid tail v w, trace.timed = front ++ mid ++ tail ∧
    ThroughPoll s api exports process samples due f.old f.abi f.opened f.reg f.result f.wait
      (.unreliableQueue f.flags f.nonzero f.unreliable) f.output ⟨trace.start,front⟩ v ∧
    ToSelect c v f.old f.choice p mid w ∧
    Suspended c Service.selectWait w (waitSet p (readFD req) (timerFD q)) tail t ∧
    SetImage t.mem p (readFD req).toNat (timerFD q).toNat ∧
    SetSpace c t.mem p (readFD req) (timerFD q) ∧
    ∃ size, PairBounds (readFD req) (timerFD q) size

theorem select_prefix (e : SelectLoans s api exports process req table q p)
    (armed : samples.wait s = .timer due) (f : Fallback samples due q) :
    ∃ tr t, AtSelectWait s api exports process req p f tr t ∧ tr.length ≤ 187 ∧
      CleanupReady (context s exports process) t.mem q p ∧ p ≠ 0 ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket ∧
      (f.old = .enabled → Ownership f.old ⟨.armed q due,reserve table q,f.old,q.handler⟩
        ⟨.cancelled,table,.enabled,q.previousHandler⟩) := by
  obtain ⟨start,v,run,n,_,active,grant,memory,route,_,resource,retained,_⟩ :=
    through_poll e.entry armed table e.layout e.frame e.buffers e.apart e.fresh e.owner f.old f.abi
      f.opened f.valid f.reg f.result f.receipt f.wait
      (.unreliableQueue f.flags f.nonzero f.unreliable) f.output
  obtain ⟨size,live⟩ := e.capacity
  have bounds := pair_bounds e.fresh e.owner live
  have read := memory.effect.readable _ _ (canRead_slice _ _ 200 4 _ (by decide) e.frame)
  have write := (memory.effect.writable _ _).trans e.entry.wait.frame
  have area := e.allocation.keep memory.effect
  obtain ⟨mid,w,path,k,pre⟩ := to_select e.entry.area ⟨active,route.1,write⟩ area
    (run.socket_fd e.buffers) grant.fd read grant f.choice
  obtain ⟨tail,t,call,j⟩ := enter_service Service.selectWait pre.live pre.site _ pre.args
  have prepared : AfterSelect (context s exports process) v w p (readFD req) (timerFD q) :=
    ⟨pre.live,pre.kept,set_saved e.entry.area active pre.live area pre.delta,pre.pointer,pre.delta,pre.err⟩
  have space := prepared.heap e.entry.area area grant (e.scratch.keep memory.effect) write
  have record := (run.record e.entry.area e.frame).allocate e.entry.area area pre.delta
  have handler := space.handler record e.layout.handler
    (pre.delta.readable _ _ (memory.effect.readable _ _ e.layout.area.readable))
  refine ⟨⟨start.start,start.timed ++ mid ++ tail⟩,t,
    ⟨start.timed,mid,tail,v,w,rfl,run,path,call,?_,?_,size,bounds⟩,?_,?_,area.nonnull,resource,
    retained,fun enabled => Lifetime.cancel_armed due enabled e.fresh⟩
  · rw [call.memory]; exact pre.image
  · rw [call.memory]; exact area.keep pre.delta
  · simp only [Trace.length,List.length_append] at *
    omega
  · rw [call.memory]; exact handler.ready e.entry.area active.slide grant.tls

end Timer

end Discv5.ShellReceive.MacOS.ARM64
