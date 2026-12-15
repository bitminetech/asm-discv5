import Proofs.Discv5ShellReceiveMacOSArm64FirstRequest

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

theorem Execution.local_peer (e : WaitLoans s api exports process)
    (h : Execution s exports api samples tr actions v) {xs rest : List Observation} {u : State}
    (pre : BeforeWait s a) (start : Starts s api samples tr xs u) (eq : tr.body = xs ++ rest)
    (safe : ∀ o ∈ xs, Independent a o) (b : BitVec 8)
    (n : Nat) (within : n ≤ tr.start.entry.length + tr.start.clock.length + xs.length) :
    ∃ mid, AtCut s exports api samples tr s n mid ∧
      AtCut s exports api samples tr (patch s a b) n (patch mid a b) := by
  have before := h.entry_apart e pre.code pre.frame
  obtain ⟨_,front,_⟩ := h
  obtain ⟨_,now,run⟩ := start
  by_cases early : n ≤ tr.start.entry.length
  · obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes front.block b before n
    exact ⟨mid,.entry early path,.entry early other⟩
  have lead := LinkedRun.commute front.block b before
  by_cases inClock : n ≤ tr.start.entry.length + tr.start.clock.length
  · let k := n - tr.start.entry.length
    have bounded : k ≤ tr.start.clock.length := by unfold k; omega
    obtain ⟨mid,path,_⟩ := Clock.split_at now k
    have other := Clock.shift e pre.clock path b
    rw [show n = tr.start.entry.length+k by unfold k; omega]
    exact ⟨mid,.clock bounded front.block path,.clock bounded lead other⟩
  let k := n - (tr.start.entry.length + tr.start.clock.length)
  have fit : k ≤ xs.length := by unfold k; omega
  have bounded : k ≤ tr.body.length := by rw [eq,List.length_append]; omega
  obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes run b safe k
  have same : tr.body.take k = xs.take k := by rw [eq,List.take_append_of_le_length fit]
  rw [← same] at path other
  have returned := Clock.shift_full e pre.clock now b
  rw [show n = tr.start.entry.length + tr.start.clock.length + k by unfold k; omega]
  exact ⟨mid,.body bounded front.block now (.localRun path),.body bounded lead returned (.localRun other)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
