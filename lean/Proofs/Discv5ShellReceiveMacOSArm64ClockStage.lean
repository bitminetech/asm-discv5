import Proofs.Discv5ShellReceiveMacOSArm64PollStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {trace : Trace} {u v w : State}

theorem clock_segment (path : Segment c.base c.stop s tr t)
    (data : ClockReads s.sp tr) (stack : s.sp = c.sp) (mem : t.mem = s.mem)
    (limit : tr.length ≤ n) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s t l l n [] := by
  apply Stage.widen _ limit
  apply Stage.segment path current (current.same mem) area
  intro a m o ho
  have frame : Apart a s.sp 272 := by rw [stack]; exact (area.data _ m).1
  obtain ⟨rd,wr⟩ := data o ho
  refine ⟨?_,by simp [wr]⟩
  intro p size eq
  rcases rd with r | r | r <;> rw [r] at eq
  · contradiction
  · cases eq; exact frame.subspan 220 4 (by decide)
  · cases eq; exact frame.subspan 216 8 (by decide)

def continuousSite : Service.Site 23 .continuous :=
  ⟨continuousImport,List.getElem_mem (by decide : 1 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

def continuousCheck (c : Context) (abi : ABICompletion) : Contract :=
  expects .continuous .continuous c.sp (sitePC c.base 24) abi
    (fun dest reply => reply.value = abi.value ∧ reply.memory = dest.mem)

theorem future_stage (h : FutureRun c.base c.stop c.exports s abi tr t)
    (finish : Active c t) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s t l (l.advance c continuousImport) 29 [continuousCheck c abi] := by
  obtain ⟨_,_,_,_,_,_,_,run,len,reads,pc,live,mem,sp,kept⟩ := h
  have active := finish.replace (t := s) sp.symm
    ⟨kept.socket.symm,kept.deadline.symm,kept.event.symm⟩ live (by rw [← mem];exact finish.loans)
  obtain ⟨_,v,_,call,post⟩ := invoke continuousSite active pc .continuous rfl abi ⟨abi.value,s.mem⟩
  have first := (call.fixed_visit active current area).stage
  have eq : v = returnedContinuous c.base c.exports s abi := call.finish
  rw [eq] at first
  have last := clock_segment run reads active.stack mem len first.loaded area
  exact first.append last

theorem scale_stage {start : StartTrace}
    (pre : BeforeImport s exports api samples trace w)
    (clock : Discv5.ShellNow.ARM64.System.Returned .macos (LocalCall.now.target s.pc) api
      (LocalCall.now.link s.pc) samples.first (Now.childState s) start.clock v)
    (h : ScaleRun s.pc (s.readReg64 .lr) exports v samples.params samples.scale tr u)
    (current : LoadedAt (context s exports p) (afterScale s w samples) l)
    (area : LoadArea watch (context s exports p)) :
    Stage watch (context s exports p) (afterScale s w samples) u l l 10 [] := by
  obtain ⟨_,_,_,_,path,_,_,_,tail,n,len,reads,mem,_⟩ := h
  obtain ⟨⟨x,now,lead⟩,_,_,sp,_⟩ := pre
  rw [(now.unique clock).1] at lead
  have eq := (Retired.same_length (step := LinkedStep s.pc (s.readReg64 .lr))
    linked_unique lead path.block n.symm).2
  subst w
  have stack : (timebaseArgs v).sp = savedBase s := sp
  have same : afterScale s (beforeTimebase s.pc (timebaseArgs v)) samples =
      returnedTimebase s.pc exports (timebaseArgs v) samples.params samples.scale := by
    unfold afterScale returnedTimebase
    rw [stack]
    exact (Binding.stub_arguments (exports timebaseImport.symbol)
      (beforeTimebase s.pc (timebaseArgs v))).reply _ _ |>.symm
  rw [same] at current ⊢
  exact clock_segment tail reads stack mem len current area

end Timer

end Discv5.ShellReceive.MacOS.ARM64
