import Proofs.Discv5ShellReceiveMacOSX86ClockCut
import Proofs.Discv5ShellReceiveMacOSX86Take

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000


namespace Timer

variable {s v : Cpu} {api a : Val} {exports : String → Val}
    {tr : Trace} {actions : List Action} {rights : Clock.Rights} {c : ClockReply}

def Trace.body (tr : Trace) := tr.dispatch ++ tr.timed

structure Separate (s : Cpu) (tr : Trace) (actions : List Action) (a : Val) : Prop where
  before : ∀ o ∈ tr.entry, Independent a o
  now : Clock.Elsewhere (clockChild s) a
  body : ∀ o ∈ tr.body, Independent a o
  boundaries : ∀ x ∈ actions, x.apart s.rip a

/-- The program image, stop address and clock interface stay fixed as
a concurrent write changes the state at an instruction boundary. -/
inductive AtCut (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply)
    (tr : Trace) (start : Cpu) : Nat → Cpu → Prop where
  | entry {n mid} (fit : n ≤ tr.entry.length)
      (path : LinkedRun s.rip (continuation s) start (tr.entry.take n) mid) :
      AtCut s exports api c tr start n mid
  | clock {n call mid} (fit : n ≤ tr.clock.length)
      (lead : LinkedRun s.rip (continuation s) start tr.entry call)
      (path : Clock.Portion s api c call (tr.clock.take n) mid) :
      AtCut s exports api c tr start (tr.entry.length+n) mid
  | body {n call next mid} (fit : n ≤ tr.body.length)
      (lead : LinkedRun s.rip (continuation s) start tr.entry call)
      (now : Clock.Complete s api c call tr.clock next)
      (path : Prefix s.rip (continuation s) exports next (tr.body.take n) mid) :
      AtCut s exports api c tr start (tr.entry.length+tr.clock.length+n) mid

theorem Execution.prefix_peer (e : EntryLoans s exports) (map : Clock.Mapping s api rights)
    (h : Execution s exports api c tr actions v) (away : Separate s tr actions a) (b : BitVec 8)
    (n : Nat) (within : n ≤ tr.length) :
    ∃ mid, AtCut s exports api c tr s n mid ∧
      AtCut s exports api c tr (patch s a b) n (patch mid a b) := by
  obtain ⟨x,front,now,run⟩ := h
  by_cases early : n ≤ tr.entry.length
  · obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes front.block b away.before n
    exact ⟨mid,.entry early path,.entry early other⟩
  have lead := LinkedRun.commute front.block b away.before
  by_cases inClock : n ≤ tr.entry.length + tr.clock.length
  · let k := n - tr.entry.length
    have bounded : k ≤ tr.clock.length := by unfold k; omega
    obtain ⟨mid,path,_⟩ := Clock.split_at now.1 k
    have other := Clock.shift e map away.now path b
    rw [show n = tr.entry.length+k by unfold k; omega]
    exact ⟨mid,.clock bounded front.block path,.clock bounded lead other⟩
  let k := n - (tr.entry.length + tr.clock.length)
  have bounded : k ≤ tr.body.length := by
    simp only [Trace.length,Trace.body,List.length_append,k] at *
    omega
  obtain ⟨mid,path,other⟩ := Replay.take_commutes run b away.body away.boundaries k
  have returned := Clock.shift_full e map away.now now b
  rw [show n = tr.entry.length + tr.clock.length + k by unfold k; omega]
  exact ⟨mid,.body bounded front.block now path,.body bounded lead returned other⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
