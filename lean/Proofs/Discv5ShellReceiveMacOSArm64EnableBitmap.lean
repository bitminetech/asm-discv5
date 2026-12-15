import Proofs.Discv5ShellReceiveMacOSArm64EnablePending

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


def BeforeSelect (r : Retry i samples due) (a : Allocation i r.queue) (tr : Trace) (v : State) :=
  let c := context i.s i.exports i.process
  ∃ front mid prepare tail t w, tr.timed = front ++ mid ++ prepare ++ tail ∧
    ThroughPoll i.s i.api i.exports i.process samples due i.old r.abi r.opened r.reg r.result r.wait
      (.unreliableQueue r.flags r.nonzero r.unreliable) r.output ⟨tr.start,front⟩ t ∧
    SetRun c t i.old r.choice a.addr mid w ∧
    Segment c.base c.stop w prepare (restoreArgs w) ∧
    Suspended c Service.enableSelect (restoreArgs w) (.common (.cancelState (cancelWord i.old) 0)) tail v ∧
    SetImage v.mem a.addr (readFD i.req).toNat (timerFD r.queue).toNat

theorem before_select (g : Grants i) (mode : samples.wait i.s = .timer due)
    (r : Retry i samples due) (a : Allocation i r.queue) :
    ∃ tr v, BeforeSelect r a tr v ∧ tr.length ≤ 178 ∧
      ActiveQueue i r.queue due a.addr v ∧ a.addr ≠ 0 ∧ a.Restored := by
  let c := context i.s i.exports i.process
  obtain ⟨start,t,run,n,_,active,grant,memory,route,_,resource,retained,_⟩ :=
    through_poll g.entry mode i.table r.layout g.frame g.buffers g.apart r.fresh g.socket i.old r.abi
      r.opened r.valid r.reg r.result r.receipt r.wait
      (.unreliableQueue r.flags r.nonzero r.unreliable) r.output
  have read := memory.effect.readable _ _ (Discv5.ENREndpoint.ARM64.canRead_slice _ _ 200 4 _ (by decide) g.frame)
  have write := (memory.effect.writable _ _).trans g.entry.wait.frame
  have area := a.space.keep memory.effect
  obtain ⟨mid,w,body,j,pre⟩ := set_run g.entry.area ⟨active,route.1,write⟩ area
    (run.socket_fd g.buffers) grant.fd read grant.close.queue i.old r.choice
  have saved : SavedMode c w i.old := ⟨pre.delta.readable _ _ grant.readable,
    (set_frame32 g.entry.area area pre.delta 224 (by decide)).trans grant.mode⟩
  obtain ⟨prepare,k,path,h,pc,frame,arg,_⟩ := enable_setup pre.live saved pre.site
  obtain ⟨tail,v,call,l⟩ := enter_service Service.enableSelect h pc _ arg
  have prepared : AfterSelect c t w a.addr (readFD i.req) (timerFD r.queue) :=
    ⟨pre.live,pre.kept,set_saved g.entry.area active pre.live area pre.delta,pre.pointer,pre.delta,pre.err⟩
  have space := prepared.heap g.entry.area area grant (a.scratch.keep memory.effect) write
  have record := (run.record g.entry.area g.frame).allocate g.entry.area area pre.delta
  have handler := space.handler record r.layout.handler
    (pre.delta.readable _ _ (memory.effect.readable _ _ r.layout.area.readable))
  have mem := call.memory.trans frame.memory
  refine ⟨⟨start.start,start.timed ++ mid ++ prepare ++ tail⟩,v,
    ⟨start.timed,mid,prepare,tail,t,w,rfl,run,body,path,call,?_⟩,?_,
    ⟨resource,⟨retained,?_,by simp [reserve]⟩,fun enabled => Lifetime.cancel_armed due enabled r.fresh⟩,
    area.nonnull,(g.select r a).lifetime i.old i.owners a.identity a.available⟩
  · rw [mem]; exact pre.image
  · simp only [Trace.length,List.length_append] at *
    omega
  · rw [mem]; exact handler.ready g.entry.area active.slide grant.tls

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
