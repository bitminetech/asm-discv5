import Proofs.Discv5ShellReceiveMacOSX86ReturnSite

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

structure CancelDetached (i : Input) (q : Queue) : Prop where
  pop : Ownership i.old ⟨.disabledForClose q,reserve i.table q,.disabled,q.handler⟩
    ⟨.handlerRemoved q,reserve i.table q,.disabled,q.previousHandler⟩
  close : Ownership i.old ⟨.handlerRemoved q,reserve i.table q,.disabled,q.previousHandler⟩
    ⟨.detached q,i.table,.disabled,q.previousHandler⟩
  cancel : Ownership i.old ⟨.detached q,i.table,.disabled,q.previousHandler⟩
    ⟨.cancelled,i.table,.enabled,q.previousHandler⟩
  removed : i.table q.fd = none

theorem cancel_detached {q : Queue} (enabled : i.old = .enabled) (fresh : Fresh i.table q)
    (d : Released i.old i.table q) : CancelDetached i q :=
  ⟨d.pop,d.close,.cancelAfterDetach _ _ enabled (by rw [fresh.free];simp),fresh.free⟩

def ResponseData.cancellation : Response i c → Prop
  | .single .. => False
  | .noQueue .. =>
    let head := UInt64.ofBitVec (i.s.mem.readSize .q (i.process.thread+8))
    Ownership i.old ⟨.disabledForAcquire,i.table,.disabled,head⟩
      ⟨.cancelled,i.table,.enabled,head⟩
  | .registration _ _ q .. => CancelDetached i q.q
  | .pair _ _ r .. => CancelDetached i r.q
  | .noSet _ _ r .. => CancelDetached i r.q
  | .selected _ _ r a .. => CancelDetached i r.q ∧ a.Restored i.old i.table i.req

theorem restore_resources (mode : waitPlan i.s c = .timer due)
    (enabled : i.old = .enabled) (r : Response i c) (res : r.resources) : r.cancellation := by
  cases r with
  | single one =>
    rw [mode] at one
    rcases one with h|h <;> contradiction
  | noQueue _ _ _ output failed =>
    exact Ownership.cancelAfterAllocationFailure _ _ output.errno enabled failed.2
  | registration _ _ q =>
    obtain ⟨_,_,_,d⟩ := res
    exact cancel_detached enabled q.fresh d
  | pair _ _ r =>
    obtain ⟨_,_,d⟩ := res
    exact cancel_detached enabled r.fresh d.closed
  | noSet _ _ r =>
    exact cancel_detached enabled r.fresh (released i.old r.fresh)
  | selected _ _ r a =>
    obtain ⟨_,restored⟩ := res
    exact ⟨cancel_detached enabled r.fresh (released i.old r.fresh),restored⟩

/-- Only the prefix up to the restoration call executes on cancellation.
The ordinary suffix witnesses reachability of that call. -/
theorem canceled_at_restore (g : Loans i) (mode : waitPlan i.s c = .timer due)
    (enabled : i.old = .enabled) (r : Response i c) :
    ∃ tr t, r.run tr t ∧ RestoreSite i.s i.exports i.old tr.timed ∧ tr.length ≤ 228 ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ r.cancellation ∧ Owns i.table i.req.socket := by
  obtain ⟨tr,t,_,path,_,final,res⟩ := completed g r
  exact ⟨tr,t,path,timed_restore mode r path,final.bound,final.clock,
    restore_resources mode enabled r res,g.socket⟩

def PauseData.cleanup (v : Cpu) : Pause i c → Prop
  | .registration _ _ q _ => CleanupReady i.s i.exports i.process v.mem i.old q.q 0
  | .pair _ _ r => CleanupReady i.s i.exports i.process v.mem i.old r.q 0
  | .selected _ _ r a => CleanupReady i.s i.exports i.process v.mem i.old r.q a.ptr
  | _ => Owns i.table i.req.socket

theorem suspended_cleanup (g : Loans i) (pause : Pause i c) :
    ∃ tr v, pause.path tr v ∧ tr.length ≤ 164 ∧ ClockGranted i.s i.api i.rights tr.clock ∧
      v.ms = none ∧ pause.ownership v ∧ pause.cleanup v := by
  obtain ⟨tr,v,run,n,clock,live,ownership⟩ := suspended g pause
  refine ⟨tr,v,run,n,clock,live,ownership,?_⟩
  cases pause with
  | registration _ _ q =>
    obtain ⟨_,held,_⟩ := ownership
    exact held.ready.ready g.entry.layout g.set.toCleanupTargets q.loc
  | pair _ _ r =>
    obtain ⟨⟨_,held,_⟩,_⟩ := ownership
    exact held.ready.ready g.entry.layout g.set.toCleanupTargets r.loc
  | selected _ _ r =>
    obtain ⟨⟨_,held,_⟩,_⟩ := ownership
    exact held.ready.ready g.entry.layout g.set.toCleanupTargets r.loc
  | _ => exact g.socket

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
