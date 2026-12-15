import Proofs.Discv5ShellReceiveMacOSArm64PauseArrival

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

open Discv5.ShellReceive (received)
variable {trace : Trace} {actions : List Action}

theorem reach_pause (g : Grants i) (load : LoadGrants watch i l)
    (h : Execution i.s i.exports i.api samples trace actions t) (last : ExternalPC i.s.pc t.pc)
    (p : Pause i samples) (heap : p.heap watch) : p.arrival watch l trace := by
  cases p with
  | single mode =>
    exact h.single_poll_physical g.entry.wait load.layout last load.initial load.area load.socket g.buffers mode samples.first
  | singleSocket mode flags ready out ok wait =>
    exact h.single_receiving_physical g.entry.wait load.layout last load.initial load.area load.socket g.buffers
      mode g.entry.tls wait ok rfl samples.first
  | registration _ mode q =>
    exact ⟨h.registration_physical g.entry load.layout last load.initial mode
        q.layout g.frame q.fresh g.socket i.old q.abi.setup q.abi.install q.valid load.area load.handler,
      h.enable_timer_physical g.entry load.layout last load.initial mode
        q.layout g.frame q.fresh g.socket i.old q.abi.setup q.valid load.area load.handler⟩
  | pair _ mode r =>
    exact h.pair_physical g.entry load.layout last load.initial mode r.layout g.frame g.buffers
        g.apart r.fresh g.socket i.old r.abi r.valid r.result r.receipt r.wait
        load.area load.handler load.socket
  | pairSocket _ mode r x y ready out =>
    exact h.receiving_physical g.entry load.layout last load.initial mode r.layout g.frame g.buffers
        g.apart r.fresh g.socket i.old r.abi r.valid r.result r.receipt r.wait out samples.first
        load.area load.handler load.socket
  | selected _ mode r a =>
    exact ⟨h.select_wait_physical (g.select r a) load.layout last load.initial mode (r.fallback a)
        load.area load.handler load.socket heap,
      h.enable_select_physical (g.select r a) load.layout last load.initial mode (r.fallback a)
        load.area load.handler load.socket heap⟩
  | selectedSocket _ mode r a timer out =>
    exact h.selected_receiving_physical (g.select r a) load.layout last load.initial mode (r.fallback a)
        load.area load.handler load.socket heap out load.nested load.write samples.first a.separate

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
