import Proofs.Discv5ShellReceiveMacOSArm64ClockCut
import Proofs.Discv5ShellReceiveMacOSArm64Take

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


namespace Timer

variable {s v : State} {api a : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}

def Trace.body (tr : Trace) := tr.start.decision ++ tr.timed

structure Separate (s : State) (tr : Trace) (actions : List Action) (a : Address) : Prop where
  before : ∀ o ∈ tr.start.entry, Independent a o
  now : Clock.Elsewhere (Now.childState s) a
  body : ∀ o ∈ tr.body, Independent a o
  boundaries : ∀ x ∈ actions, x.apart s.pc a

/-- The program image, stop address and clock interface stay fixed as
a concurrent write changes the state at an instruction boundary. -/
inductive AtCut (s : State) (exports : String → Address) (api : Address) (samples : ClockSamples)
    (tr : Trace) (start : State) : Nat → State → Prop where
  | entry {n mid} (fit : n ≤ tr.start.entry.length)
      (path : LinkedRun s.pc (s.readReg64 .lr) start (tr.start.entry.take n) mid) :
      AtCut s exports api samples tr start n mid
  | clock {n call mid} (fit : n ≤ tr.start.clock.length)
      (lead : LinkedRun s.pc (s.readReg64 .lr) start tr.start.entry call)
      (path : Clock.Portion s api samples.first call (tr.start.clock.take n) mid) :
      AtCut s exports api samples tr start (tr.start.entry.length+n) mid
  | body {n call next mid} (fit : n ≤ tr.body.length)
      (lead : LinkedRun s.pc (s.readReg64 .lr) start tr.start.entry call)
      (now : Clock.Complete s api samples.first call tr.start.clock next)
      (path : Prefix s.pc (s.readReg64 .lr) exports next (tr.body.take n) mid) :
      AtCut s exports api samples tr start (tr.start.entry.length+tr.start.clock.length+n) mid

theorem Execution.prefix_peer (e : WaitLoans s api exports process)
    (h : Execution s exports api samples tr actions v) (away : Separate s tr actions a) (b : BitVec 8)
    (n : Nat) (within : n ≤ tr.length) :
    ∃ mid, AtCut s exports api samples tr s n mid ∧
      AtCut s exports api samples tr (patch s a b) n (patch mid a b) := by
  obtain ⟨x,front,now,run⟩ := h
  by_cases early : n ≤ tr.start.entry.length
  · obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes front.block b away.before n
    exact ⟨mid,.entry early path,.entry early other⟩
  have lead := LinkedRun.commute front.block b away.before
  by_cases inClock : n ≤ tr.start.entry.length + tr.start.clock.length
  · let k := n - tr.start.entry.length
    have bounded : k ≤ tr.start.clock.length := by unfold k; omega
    obtain ⟨mid,path,_⟩ := Clock.split_at now k
    have other := Clock.shift e away.now path b
    rw [show n = tr.start.entry.length+k by unfold k; omega]
    exact ⟨mid,.clock bounded front.block path,.clock bounded lead other⟩
  let k := n - (tr.start.entry.length + tr.start.clock.length)
  have bounded : k ≤ tr.body.length := by
    simp only [Trace.length,StartTrace.length,Trace.body,List.length_append,k] at *
    omega
  obtain ⟨mid,path,other⟩ := Replay.take_commutes run b away.body away.boundaries k
  have returned := Clock.shift_full e away.now now b
  rw [show n = tr.start.entry.length + tr.start.clock.length + k by unfold k; omega]
  exact ⟨mid,.body bounded front.block now path,.body bounded lead returned other⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
