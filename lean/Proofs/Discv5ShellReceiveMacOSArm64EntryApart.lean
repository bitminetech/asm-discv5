import Proofs.Discv5ShellReceiveMacOSArm64EntryAccess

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

theorem EntryAccess.apart {s : State} {o : Observation} {a : Address} (h : EntryAccess s o)
    (code : Apart a o.pc 4) (frame : Apart a (savedBase s) 64) : Independent a o := by
  refine ⟨code, ?_, ?_⟩
  · intro p n r
    rw [h.1] at r
    contradiction
  · intro p n w
    rcases h.2 with none | ⟨i, atPair⟩
    · rw [none] at w
      contradiction
    rw [atPair] at w
    cases w
    intro j lt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame _ (by have := i.isLt; omega)

namespace Timer

theorem Execution.entry_apart {s t : State} {api a : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}
    (r : Execution s exports api samples tr actions t) (e : WaitLoans s api exports process)
    (code : ∀ i : Slot, Apart a (sitePC s.pc i.val) 4) (frame : Apart a (savedBase s) 64) :
    ∀ o ∈ tr.start.entry, Independent a o := by
  intro o h
  obtain ⟨i,pc⟩ := r.choose_spec.1.fetch_sites o h
  exact (r.entry_access e o h).apart (by rw [pc]; exact code i) frame

end Timer

end Discv5.ShellReceive.MacOS.ARM64
