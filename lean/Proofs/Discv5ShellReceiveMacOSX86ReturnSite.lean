import Proofs.Discv5ShellReceiveMacOSX86RestoreSite

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

variable {tr : Trace} {t : Cpu}

theorem pair_restore {r : Receipt i c due} {poll : PairPollResult due c.value.toNat}
    {out : PairOutput poll} {udp : Datagram i.req} (path : PairPath r poll out udp tr t) :
    RestoreSite i.s i.exports i.old tr.timed := by
  unfold PairPath at path
  split at path
  · obtain ⟨front,tail,w,eq,body,_⟩ := path
    obtain ⟨pre,mid,_,join,_,ready⟩ := body
    change front = pre ++ mid at join
    rw [eq,join]
    exact ((ReleaseIdle.site ready).prepend pre).append tail
  · obtain ⟨_,_,_,eq,_,idle⟩ := path
    rw [eq]
    exact idle.site.prepend _

theorem selected_restore {r : Retry i c due} {a : Allocation i.s i.process r.q i.owners}
    {sel : SelectCompletion due c.value.toNat} {out : SelectOutput sel} {udp : Datagram i.req}
    (path : SelectPath r a sel out udp tr t) :
    RestoreSite i.s i.exports i.old tr.timed := by
  unfold SelectPath at path
  split at path
  · obtain ⟨front,tail,w,eq,body,_⟩ := path
    obtain ⟨pre,mid,_,join,_,ready⟩ := body
    change front = pre ++ mid at join
    rw [eq,join]
    exact ((HeapIdle.site ready).prepend pre).append tail
  · obtain ⟨_,_,_,eq,_,idle⟩ := path
    rw [eq]
    exact idle.site.prepend _

theorem timed_restore (mode : waitPlan i.s c = .timer due) (r : Response i c)
    (path : r.run tr t) : RestoreSite i.s i.exports i.old tr.timed := by
  cases r with
  | single one =>
    rw [mode] at one
    rcases one with h|h <;> contradiction
  | noQueue =>
    obtain ⟨_,_,_,_,eq,_,failure⟩ := path
    rw [eq]
    exact failure.site.prepend _
  | registration =>
    obtain ⟨_,_,_,_,eq,_,error⟩ := path
    rw [eq]
    exact error.site.prepend _
  | pair _ _ r p out _ udp =>
    exact pair_restore (r := r) (poll := p) (out := out) (udp := udp) path
  | noSet =>
    obtain ⟨_,_,_,eq,_,failure⟩ := path
    rw [eq]
    exact failure.site.prepend _
  | selected _ _ r a sel out udp =>
    exact selected_restore (r := r) (a := a) (sel := sel) (out := out) (udp := udp) path

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
