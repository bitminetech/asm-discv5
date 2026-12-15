import Proofs.Discv5ShellReceiveMacOSX86EditedClock

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000


namespace Timer

variable {s v : Cpu} {api a : Val} {exports : String → Val}
    {tr : Trace} {actions : List Action} {rights : Clock.Rights} {c : ClockReply}

variable {binder : Val} {edits : ByteEdits} {xs : List Access} {schedule : List Binding.Event}

structure PhysicalSeparate (s : Cpu) (tr : Trace) (xs : List Access) (schedule : List Binding.Event) (a : Val) : Prop where
  before : ∀ o ∈ tr.entry, Independent a o
  now : Clock.Elsewhere (clockChild s) a
  body : ∀ o ∈ xs, Independent a o
  boundaries : ∀ x ∈ schedule, Binding.EventFree s.rip a x

/-- The program image, stop address and clock interface stay fixed as
a concurrent write changes the state at an instruction boundary. -/
inductive PhysicalCut (binder : Val) (xs : List Access) (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply)
    (tr : Trace) (start : Cpu) : Nat → Cpu → Prop where
  | entry {n mid} (fit : n ≤ tr.entry.length)
      (path : LinkedRun s.rip (continuation s) start (tr.entry.take n) mid) :
      PhysicalCut binder xs s exports api c tr start n mid
  | clock {n call mid} (fit : n ≤ tr.clock.length)
      (lead : LinkedRun s.rip (continuation s) start tr.entry call)
      (path : Clock.Portion s api c call (tr.clock.take n) mid) :
      PhysicalCut binder xs s exports api c tr start (tr.entry.length+n) mid
  | body {n call next mid} (fit : n ≤ xs.length)
      (lead : LinkedRun s.rip (continuation s) start tr.entry call)
      (now : Clock.Complete s api c call tr.clock next)
      (path : Binding.PartialRun s.rip (continuation s) binder exports next (xs.take n) mid) :
      PhysicalCut binder xs s exports api c tr start (tr.entry.length+tr.clock.length+n) mid

theorem Physical.prefix_peer (e : EntryLoans s exports) (map : Clock.Mapping s api rights)
    (h : Physical s exports api binder c edits tr xs schedule v)
    (safe : ∀ w ∈ edits, Clock.Elsewhere (clockChild s) w.1)
    (away : PhysicalSeparate s tr xs schedule a) (b : BitVec 8)
    (n : Nat) (within : n ≤ tr.entry.length + tr.clock.length + xs.length) :
    ∃ mid, PhysicalCut binder xs s exports api c tr (changeBytes edits s) n mid ∧
      PhysicalCut binder xs s exports api c tr (patch (changeBytes edits s) a b) n (patch mid a b) := by
  obtain ⟨front,x,now,run⟩ := h
  by_cases early : n ≤ tr.entry.length
  · obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes front b away.before n
    exact ⟨mid,.entry early path,.entry early other⟩
  have lead := LinkedRun.commute front b away.before
  by_cases inClock : n ≤ tr.entry.length + tr.clock.length
  · let k := n - tr.entry.length
    have bounded : k ≤ tr.clock.length := by unfold k; omega
    obtain ⟨mid,path,_⟩ := Clock.split_at now.1 k
    have other := Clock.edited_shift e map safe away.now path b
    rw [show n = tr.entry.length+k by unfold k; omega]
    exact ⟨mid,.clock bounded front path,.clock bounded lead other⟩
  let k := n - (tr.entry.length + tr.clock.length)
  have bounded : k ≤ xs.length := by
    unfold k; omega
  obtain ⟨mid,path,other⟩ := (Binding.Run.peer run away.body away.boundaries b).2 k
  have returned := Clock.edited_full e map safe away.now now b
  rw [show n = tr.entry.length + tr.clock.length + k by unfold k; omega]
  exact ⟨mid,.body bounded front now path,.body bounded lead returned other⟩

theorem Physical.peer (e : EntryLoans s exports) (map : Clock.Mapping s api rights)
    (h : Physical s exports api binder c edits tr xs schedule v)
    (safe : ∀ w ∈ edits, Clock.Elsewhere (clockChild s) w.1)
    (away : PhysicalSeparate s tr xs schedule a) (b : BitVec 8) :
    Physical s exports api binder c (edits ++ [(a,b)]) tr xs
      (schedule.map (Binding.changeEvent a b)) (patch v a b) := by
  obtain ⟨front,x,now,run⟩ := h
  have add (u : Cpu) : changeBytes (edits ++ [(a,b)]) u = patch (changeBytes edits u) a b := by
    simp only [changeBytes,ByteEdits.applyTo,List.foldl_append,List.foldl_cons,List.foldl_nil]
  simp only [Physical,add]
  exact ⟨LinkedRun.commute front b away.before,_,Clock.edited_full e map safe away.now now b,
    (Binding.Run.peer run away.body away.boundaries b).1⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
