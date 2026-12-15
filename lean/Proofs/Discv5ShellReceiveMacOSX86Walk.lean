import Proofs.Discv5ShellReceiveMacOSX86AmbientChild
import Proofs.Discv5ShellReceiveMacOSX86RestoreCancelExit

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000


variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
  {base stop : Val} {tr : List Access}

variable {api : Val} {c : ClockReply} {old : CancelState} {q : Queue}
    {pc : Nat} {op : Service} {req : ReceiveRequest}

/-- Projection of the typed exchange onto its ABI transfers. Values supplied by
libSystem are unrestricted here. The exchange relations specify those values. -/
inductive Walk (base stop : Val) (exports : String → Val) : Cpu → List Access → Cpu → Prop where
  | body {s t tr} (run : Segment base stop s tr t) : Walk base stop exports s tr t
  | stub {s t tr} {i : Image UInt8} (member : i ∈ intelImages)
      (run : ImportedExec base i s tr t) : Walk base stop exports s tr t
  | endpoint {s t tr} {g : Discv5.Zero.X86_64.Grants}
      (entry : Discv5.ShellEndpoint.X86_64.Entry .macos g s)
      (target : s.rip = LocalCall.target base .endpoint)
      (link : Discv5.ShellEndpoint.X86_64.continuation s = LocalCall.link base .endpoint)
      (access : ∀ obs ∈ tr, Discv5.ShellEndpoint.X86_64.EventGranted .macos g s obs)
      (run : Discv5.ShellEndpoint.X86_64.Completed .macos
      (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) s tr t) :
      Walk base stop exports s tr t
  | native {s : Cpu} (op : Service) (site : s.rip = exports op.symbol)
      (abi : NativeVolatile) (result : Return) : Walk base stop exports s [] (resume s abi result)
  | append {s t u a b} (first : Walk base stop exports s a t)
      (last : Walk base stop exports t b u) : Walk base stop exports s (a ++ b) u

theorem Walk.ambient (path : Walk base stop exports s tr u) : Ambient s u := by
  induction path with
  | body run => exact run.ambient
  | stub member run => exact run.ambient member
  | endpoint _ _ _ _ run => exact endpoint_ambient run
  | native => exact ambient_native _ _ _ _
  | append _ _ a b => exact a.trans b

theorem Walk.finish (path : Walk base stop exports u tr v) (op : Service)
    (site : v.rip = exports op.symbol) (abi : NativeVolatile) (result : Return) :
    Walk base stop exports u tr (resume v abi result) := by
  simpa only [List.append_nil] using path.append (.native op site abi result)

theorem Segment.walk (h : Segment base stop u tr v) : Walk base stop exports u tr v :=
  .body h

theorem ServiceRun.walk {i : Image UInt8} (h : ServiceRun s u exports i v)
    (member : i ∈ intelImages) : Walk s.rip (continuation s) exports u
      ([observe u (importedCall i)] ++ stubTrace (beforeService i u) i) v :=
  .append (.body h.1) (.stub member h.2.1)

namespace Timer

theorem Call.walk {site : Site pc op} {arg : NativeRequest}
    (h : Call s exports site u arg tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  rw [h.trace]
  exact h.steps.walk site.member

theorem Invocation.walk {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {result : Return} (h : Invocation s exports site u arg abi result tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  rw [h.finish]
  exact h.call.walk.finish op h.call.symbol _ _

def Journey (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply) (t : Trace) (v : Cpu) :=
  ∃ x y, Segment s.rip (continuation s) s t.entry (clockChild s) ∧
    Clock.Returned api (LocalCall.link s.rip .now) c (clockChild s) t.clock x ∧
    Segment s.rip (continuation s) x t.dispatch y ∧ Walk s.rip (continuation s) exports y t.timed v

theorem Journey.ambient {t : Trace} (h : Journey s exports api c t v) : Ambient s v := by
  obtain ⟨_,_,front,now,dispatch,last⟩ := h
  exact front.ambient.trans ((clock_ambient now.1).trans (dispatch.ambient.trans last.ambient))

theorem Journey.append {t : Trace} {front tail : List Access}
    (h : Journey s exports api c {t with timed := front} u) (eq : t.timed = front ++ tail)
    (w : Walk s.rip (continuation s) exports u tail v) : Journey s exports api c t v := by
  obtain ⟨x,y,a,b,d,e⟩ := h
  exact ⟨x,y,a,b,d,eq.symm ▸ e.append w⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
