import Proofs.Discv5ShellReceiveMacOSX86DispatchEdited
import Proofs.Discv5ShellReceiveMacOSX86OpeningRuns

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellReceive (ReceiveRequest)

namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}

def firstImage : WaitPlan → Image UInt8
  | .timer _ => Site.disable.image
  | _ => pollImport

def beforeSlot (s : Cpu) : WaitPlan → List Access
  | .timer _ => toDisable s
  | mode => toPoll s mode

theorem first_site (mode : WaitPlan) :
    serviceAt (firstImage mode).callOffset = some (firstService mode) ∧
      firstImage mode ∈ intelImages ∧ firstService mode ≠ .armQueue := by
  cases mode with
  | timer => exact ⟨rfl,Site.disable.member,by intro eq; cases eq⟩
  | _ => exact ⟨rfl,poll_member,by decide⟩

theorem first_safe {a : Val} (d : UntilSlot s a) (mode : WaitPlan) :
    ∀ o ∈ beforeSlot s mode, Independent a o := by
  cases mode with
  | timer => exact d.timer
  | _ => exact d.poll _

def BeforeImport (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply)
    (tr : Trace) (w : Cpu) :=
  let mode := waitPlan s c
  let i := firstImage mode
  Starts s api c tr (beforeSlot s mode) w ∧ Binding.Ready s.rip (exports i.symbol) i w ∧
    request (firstService mode) w = firstRequest s mode ∧ w.regs.rsp = sp s - 8 ∧
    Discv5.ShellEndpoint.X86_64.continuation w = importLink s.rip i

theorem Execution.before_import (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (layout : ExportLayout s.rip exports)
    (last : ExternalPC s.rip t.rip) : ∃ w, BeforeImport s exports api c tr w := by
  unfold BeforeImport
  by_cases nt : NoTimer (waitPlan s c)
  · obtain ⟨v,_,_,ready,raw,_⟩ := h.poll e.start nt layout last
    have pos : (singlePollCall v).regs.rsp = sp s := ready.state.stack
    obtain ⟨_,_,_,regs,_,link,_⟩ := service_call poll_member (by decide +kernel) ready.loans
    have stack : (beforeService pollImport (singlePollCall v)).regs.rsp = sp s - 8 := by
      change (serviceState pollImport exports (singlePollCall v)).regs.rsp = _
      rw [regs]
      exact congrArg (fun x => x-8) pos
    have arg := ready.requestAt
    rw [ready.state.stack] at arg
    have mapped := invocation_ready poll_member ready.loans
    refine ⟨beforeService pollImport (singlePollCall v),?_⟩
    rcases nt with mode | mode <;> rw [mode] at raw arg ⊢ <;>
      exact ⟨raw,mapped,arg,stack,link⟩
  obtain ⟨due,mode⟩ : ∃ due, waitPlan s c = .timer due := by
    cases eq : waitPlan s c with
    | timer due => exact ⟨due,rfl⟩
    | infinite => exact (nt (.inr eq)).elim
    | immediate => exact (nt (.inl eq)).elim
  obtain ⟨w,_,_,ready,_,_,requestEq,_,raw,_⟩ := h.timer e mode layout last
  have loans := ready.loans e.layout Site.disable
  obtain ⟨_,_,_,regs,_,link,_⟩ := service_call Site.disable.member Site.disable.normal loans
  rw [mode]
  refine ⟨beforeService Site.disable.image w,raw,invocation_ready Site.disable.member loans,
    requestEq,?_,link⟩
  change (serviceState Site.disable.image exports w).regs.rsp = _
  rw [regs]
  exact congrArg (fun x => x-8) ready.stack

end Timer

end Discv5.ShellReceive.MacOS.X86_64
