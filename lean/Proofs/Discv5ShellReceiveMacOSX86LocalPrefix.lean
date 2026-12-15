import Proofs.Discv5ShellReceiveMacOSX86FirstAccess

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000


namespace Timer

variable {s v : Cpu} {api a : Val} {exports : String → Val}
    {tr : Trace} {actions : List Action} {rights : Clock.Rights} {c : ClockReply}

theorem Execution.local_peer (e : EntryLoans s exports) (map : Clock.Mapping s api rights)
    (h : Execution s exports api c tr actions v) {xs rest : List Access} {u : Cpu}
    (pre : BeforeWait s a) (start : Starts s api c tr xs u) (eq : tr.body = xs ++ rest)
    (safe : ∀ o ∈ xs, Independent a o) (b : BitVec 8)
    (n : Nat) (within : n ≤ tr.entry.length + tr.clock.length + xs.length) :
    ∃ mid, AtCut s exports api c tr s n mid ∧
      AtCut s exports api c tr (patch s a b) n (patch mid a b) := by
  have before := h.entry_apart e pre.code pre.saves pre.link
  obtain ⟨_,front,_⟩ := h
  obtain ⟨_,now,run⟩ := start
  by_cases early : n ≤ tr.entry.length
  · obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes front.block b before n
    exact ⟨mid,.entry early path,.entry early other⟩
  have lead := LinkedRun.commute front.block b before
  by_cases inClock : n ≤ tr.entry.length + tr.clock.length
  · let k := n - tr.entry.length
    have bounded : k ≤ tr.clock.length := by unfold k; omega
    obtain ⟨mid,path,_⟩ := Clock.split_at now.1 k
    have other := Clock.shift e map pre.clock path b
    rw [show n = tr.entry.length+k by unfold k; omega]
    exact ⟨mid,.clock bounded front.block path,.clock bounded lead other⟩
  let k := n - (tr.entry.length + tr.clock.length)
  have fit : k ≤ xs.length := by unfold k; omega
  have bounded : k ≤ tr.body.length := by rw [eq,List.length_append]; omega
  obtain ⟨mid,path,other,_⟩ := LinkedRun.prefix_commutes run b safe k
  have same : tr.body.take k = xs.take k := by rw [eq,List.take_append_of_le_length fit]
  rw [← same] at path other
  have returned := Clock.shift_full e map pre.clock now b
  rw [show n = tr.entry.length + tr.clock.length + k by unfold k; omega]
  exact ⟨mid,.body bounded front.block now (.localRun path),.body bounded lead returned (.localRun other)⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
