import Proofs.Discv5ShellReceiveMacOSX86PauseArrival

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.ShellReceive (received)
variable {trace : Trace}

theorem reach_pause (g : Loans i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api c trace actions t) (last : ExternalPC i.s.rip t.rip)
    (p : Pause i c) (heap : p.heap watch) : p.arrival watch l trace := by
  -- These volatile values are used only to extend a prefix. The arrival
  -- predicates do not contain a reply from the suspended service.
  let scratch : NativeVolatile :=
    ⟨0,0,0,0,0,0,0,0,i.s.flags,i.s.xmm,i.s.mxcsr,i.s.mmx⟩
  cases p with
  | single mode =>
    exact h.single_poll_physical g.entry load.layout last load.initial load.area load.socket mode scratch
  | singleSocket mode flags ready out ok wait =>
    exact h.single_receiving_physical g.entry load.layout last load.initial load.area load.socket
      mode wait ok rfl scratch
  | registration _ mode q abi =>
    exact ⟨h.registration_physical g.entry g.set.toCleanupTargets load.layout last mode
        i.old abi abi.enable q.valid q.loc q.fresh g.socket load.initial load.area load.handler,
      h.enable_timer_physical g.entry g.set.toCleanupTargets load.layout last mode
        i.old abi q.valid q.loc q.fresh g.socket load.initial load.area load.handler⟩
  | pair _ mode r =>
    exact h.pair_physical g.entry g.targets load.layout last mode i.old r.abi.poll r.valid r.loc
        r.fresh g.socket r.result r.ok g.set.toCleanupTargets
        load.initial load.area load.handler load.socket
  | pairSocket _ mode r x y ready out =>
    exact h.receiving_physical g.entry g.targets load.layout last mode i.old r.abi g.set.toCleanupTargets
        r.valid r.loc r.fresh g.socket r.result r.ok out scratch
        load.initial load.area load.handler load.socket
  | selected _ mode r a =>
    exact ⟨h.select_wait_physical (r.loans g) load.layout last mode r.fallback
        load.initial load.area load.handler load.socket a.space heap a.abi,
      h.enable_select_physical (r.loans g) load.layout last mode r.fallback
        load.initial load.area load.handler load.socket a.space heap a.abi⟩
  | selectedSocket _ mode r a timer out =>
    exact h.selected_receiving_physical (r.loans g) load.layout last mode r.fallback
        load.initial load.area load.handler load.socket a heap out load.nested scratch

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
