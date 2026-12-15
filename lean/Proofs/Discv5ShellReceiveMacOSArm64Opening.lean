import Proofs.Discv5ShellReceiveMacOSArm64LocalPrefix

namespace Discv5.ShellReceive.MacOS.ARM64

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

variable {s t : State} {api : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}

structure FirstApart (s : State) (a : Address) : Prop extends BeforeWait s a where
  stub : Binding.StubApart (s.pc-Linked.base) timebaseImport a

def Opening (s : State) (exports : String → Address) (api : Address) (samples : ClockSamples)
    (tr : Trace) (actions : List Action) (t : State) :=
  ∃ u rest, tr.body = timebaseTrace s ++ rest ∧
    u.pc = exports NativeService.timebase.symbol ∧
    request .timebase u = .timebase (savedBase s + 216) ∧
    u.readReg64 .lr = sitePC s.pc 13 ∧
    Starts s api samples tr (timebaseTrace s) u ∧
    Replay s.pc (s.readReg64 .lr) exports u rest actions t ∧
    ∀ a, FirstApart s a → (∀ o ∈ timebaseTrace s, Independent a o) ∧
      ∀ b n, n ≤ tr.start.entry.length + tr.start.clock.length + 7 →
        ∃ mid, AtCut s exports api samples tr s n mid ∧
          AtCut s exports api samples tr (patch s a b) n (patch mid a b)

theorem Execution.opening (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) : Opening s exports api samples tr actions t := by
  obtain ⟨_,rest,eq,_,_,pc,requestEq,link,start,tail⟩ := h.timebase e layout last
  refine ⟨_,rest,eq,pc,requestEq,link,start,tail,?_⟩
  intro a free
  have safe := timebase_access free.toBeforeWait free.stub
  exact ⟨safe,Execution.local_peer e h free.toBeforeWait start eq safe⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
