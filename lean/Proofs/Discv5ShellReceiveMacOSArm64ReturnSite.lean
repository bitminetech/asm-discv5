import Proofs.Discv5ShellReceiveMacOSArm64RestoreSite

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


variable {tr : Trace} {t : State}

theorem pair_restore {r : TimerReceipt i samples due} {poll : PairPollResult due samples.origin}
    {out : PairOutput poll} {udp : Datagram i.req} (path : PairPath r poll out udp tr t) :
    RestoreSite (context i.s i.exports i.process) i.old tr.timed := by
  unfold PairPath at path
  split at path
  · obtain ⟨_,_,_,_,_,eq,_,ready,_⟩ := path
    rw [eq]
    exact (ready.site.prepend _).append _
  · obtain ⟨_,_,_,eq,_,idle⟩ := path
    rw [eq]
    apply RestoreSite.prepend
    cases idle with
    | failed _ close => exact close.site.prepend _
    | expired close => exact close.site

theorem selected_restore {r : Retry i samples due} {a : Allocation i r.queue}
    {sel : SelectCompletion due samples.origin} {out : SelectOutput sel} {udp : Datagram i.req}
    (path : SelectPath r a udp tr t sel out) :
    RestoreSite (context i.s i.exports i.process) i.old tr.timed := by
  unfold SelectPath at path
  split at path
  · obtain ⟨_,_,_,_,_,eq,_,ready,_⟩ := path
    rw [eq]
    exact (ready.site.prepend _).append _
  · obtain ⟨_,_,_,eq,_,idle⟩ := path
    rw [eq]
    apply RestoreSite.prepend
    cases idle with
    | error _ close => exact close.site.prepend _
    | expired close => exact close.site

theorem timed_restore (mode : samples.wait i.s = .timer due) (r : Response i samples)
    (path : r.run tr t) : RestoreSite (context i.s i.exports i.process) i.old tr.timed := by
  cases r with
  | single one =>
    rw [mode] at one
    rcases one with h|h <;> contradiction
  | noQueue =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_,_,_,_,last,_⟩ := path
    rw [eq]
    exact (last.site.prepend _).append _
  | registration =>
    obtain ⟨_,_,_,_,_,eq,_,error⟩ := path
    rw [eq]
    apply RestoreSite.prepend
    cases error with
    | syscall _ last => exact last.site.prepend _
    | receipt last => exact last.site
  | pair _ _ r p out _ udp =>
    exact pair_restore (r := r) (poll := p) (out := out) (udp := udp) path
  | noSet =>
    obtain ⟨_,_,_,eq,_,_,_,_,alloc,_,_,_,_,_,_,_,release,_,_,close,_⟩ := path
    rw [eq,alloc,release]
    exact ((close.site.prepend _).append _).prepend _ |>.prepend _
  | selected _ _ r a sel out udp =>
    exact selected_restore (r := r) (a := a) (sel := sel) (out := out) (udp := udp) path

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
