import Proofs.Discv5ShellReceiveMacOSArm64EditedClock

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

variable {binder : Address} {edits : ByteEdits} {xs : List Observation} {schedule : List Binding.Event}

structure PhysicalSeparate (s : State) (tr : Trace) (xs : List Observation) (schedule : List Binding.Event) (a : Address) : Prop where
  before : ∀ o ∈ tr.start.entry, Independent a o
  now : Clock.Elsewhere (Now.childState s) a
  body : ∀ o ∈ xs, Independent a o
  boundaries : ∀ x ∈ schedule, Binding.EventFree s.pc a x

/-- The program image, stop address and clock interface stay fixed as
a concurrent write changes the state at an instruction boundary. -/
inductive PhysicalCut (binder : Address) (xs : List Observation) (s : State) (exports : String → Address) (api : Address) (samples : ClockSamples)
    (tr : Trace) (start : State) : Nat → State → Prop where
  | entry {n mid} (fit : n ≤ tr.start.entry.length)
      (path : LinkedRun s.pc (s.readReg64 .lr) start (tr.start.entry.take n) mid) :
      PhysicalCut binder xs s exports api samples tr start n mid
  | clock {n call mid} (fit : n ≤ tr.start.clock.length)
      (lead : LinkedRun s.pc (s.readReg64 .lr) start tr.start.entry call)
      (path : Clock.Portion s api samples.first call (tr.start.clock.take n) mid) :
      PhysicalCut binder xs s exports api samples tr start (tr.start.entry.length+n) mid
  | body {n call next mid} (fit : n ≤ xs.length)
      (lead : LinkedRun s.pc (s.readReg64 .lr) start tr.start.entry call)
      (now : Clock.Complete s api samples.first call tr.start.clock next)
      (path : Binding.PartialRun s.pc (s.readReg64 .lr) binder exports next (xs.take n) mid) :
      PhysicalCut binder xs s exports api samples tr start (tr.start.entry.length+tr.start.clock.length+n) mid

theorem Physical.prefix_peer (e : WaitLoans s api exports process)
    (h : Physical s exports api binder samples edits tr xs schedule v)
    (safe : ∀ w ∈ edits, Clock.Elsewhere (Now.childState s) w.1)
    (away : PhysicalSeparate s tr xs schedule a) (b : BitVec 8)
    (n : Nat) (within : n ≤ tr.start.entry.length + tr.start.clock.length + xs.length) :
    ∃ mid, PhysicalCut binder xs s exports api samples tr (changeBytes edits s) n mid ∧
      PhysicalCut binder xs s exports api samples tr (patch (changeBytes edits s) a b) n (patch mid a b) := by
  obtain ⟨front,x,now,run⟩ := h
  by_cases early : n ≤ tr.start.entry.length
  · obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes front b away.before n
    exact ⟨mid,.entry early path,.entry early other⟩
  have lead := LinkedRun.commute front b away.before
  by_cases inClock : n ≤ tr.start.entry.length + tr.start.clock.length
  · let k := n - tr.start.entry.length
    have bounded : k ≤ tr.start.clock.length := by unfold k; omega
    obtain ⟨mid,path,_⟩ := Clock.split_at now k
    have other := Clock.edited_shift e safe away.now path b
    rw [show n = tr.start.entry.length+k by unfold k; omega]
    exact ⟨mid,.clock bounded front path,.clock bounded lead other⟩
  let k := n - (tr.start.entry.length + tr.start.clock.length)
  have bounded : k ≤ xs.length := by
    unfold k; omega
  obtain ⟨mid,path,other⟩ := (Binding.Run.peer run away.body away.boundaries b).2 k
  have returned := Clock.edited_full e safe away.now now b
  rw [show n = tr.start.entry.length + tr.start.clock.length + k by unfold k; omega]
  exact ⟨mid,.body bounded front now path,.body bounded lead returned other⟩

theorem Physical.peer (e : WaitLoans s api exports process)
    (h : Physical s exports api binder samples edits tr xs schedule v)
    (safe : ∀ w ∈ edits, Clock.Elsewhere (Now.childState s) w.1)
    (away : PhysicalSeparate s tr xs schedule a) (b : BitVec 8) :
    Physical s exports api binder samples (edits ++ [(a,b)]) tr xs
      (schedule.map (Binding.changeEvent a b)) (patch v a b) := by
  obtain ⟨front,x,now,run⟩ := h
  have add (u : State) : changeBytes (edits ++ [(a,b)]) u = patch (changeBytes edits u) a b := by
    simp only [changeBytes,ByteEdits.applyTo,List.foldl_append,List.foldl_cons,List.foldl_nil]
  simp only [Physical,add]
  exact ⟨LinkedRun.commute front b away.before,_,Clock.edited_full e safe away.now now b,
    (Binding.Run.peer run away.body away.boundaries b).1⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
