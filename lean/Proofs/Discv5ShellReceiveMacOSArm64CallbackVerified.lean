import Proofs.Discv5ShellReceiveMacOSArm64CallbackMemory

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

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

variable {watch : Address → Prop} {q : Queue} {bitmap : Address} {u : State}
    {free : Cleanup.FreeABI} {release : ReleaseABI}


def CallbackVerified (watch : Address → Prop) (i : Input) (u : State)
    (q : Queue) (bitmap : Address) (l : Loader) (free : Cleanup.FreeABI) (release : ReleaseABI) :=
  let c := context i.s i.exports i.process
  ∃ tr t k xs events, CallbackRun c u q bitmap free release tr t ∧ tr.length ≤ 15 ∧
    CallbackExit c u t q ∧ k.binder = l.binder ∧
    LoadedAt (callbackContext c u.sp) t k ∧ xs.length ≤ 31 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch c.base)
        (LinkedStep c.base c.stop) (Perform c.base c.exports)
      (Binding.ResolveEvent c.base l.binder c.exports)
      (changeBytes l.writes u) xs events (changeBytes k.writes t) (callbackChecks c u q bitmap free release) ∧
    CallbackResult c (changeBytes l.writes u) (changeBytes k.writes t) q ∧
    CallbackFacts c.base c.stop l.binder c.exports (changeBytes l.writes u)
      xs events (changeBytes k.writes t) ∧
    CallbackSafety watch i l (changeBytes l.writes u) xs events (changeBytes k.writes t)

def CanCancel (i : Input) (m : Memory) (q : Queue) (bitmap : Address) :=
  ∀ watch u l, Dispatch (context i.s i.exports i.process) m u →
    CallbackLoad watch (context i.s i.exports i.process) u l →
    CallbackSeparation (context i.s i.exports i.process) u →
    ExternalPC i.s.pc l.binder → ExternalPC i.s.pc (u.readReg64 .lr) →
    ∀ free release, CallbackVerified watch i u q bitmap l free release

theorem can_cancel {m : Memory} (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    (loc : HeadLayout i.s i.exports i.process q)
    (ready : CleanupReady (context i.s i.exports i.process) m q bitmap) :
    CanCancel i m q bitmap := by
  intro watch u l dispatch load sep loader last free release
  have tls : ∀ j < 8, Apart (i.process.thread+8+BitVec.ofNat 64 j) i.process.errnoAddress 4 := by
    intro j hj b hb eq
    exact loc.area.separate j hj (.inr ⟨b,hb,eq.symm⟩)
  obtain ⟨tr,v,k,xs,events,path,len,back,id,loaded,n,cert,result,facts⟩ :=
    ready.audit dispatch g.entry.area g.entry.wait.slide tls load sep layout loader last free release
  exact ⟨tr,v,k,xs,events,path,len,back,id,loaded,n,cert,result,facts,
    callback_safety layout loader load cert⟩

def PauseData.unwind (v : State) : Pause i samples → Prop
  | .registration _ _ q => CanCancel i v.mem q.queue 0
  | .pair _ _ r => CanCancel i v.mem r.queue 0
  | .selected _ _ r a => CanCancel i v.mem r.queue a.addr
  | _ => Owns i.table i.req.socket

theorem pause_unwind (g : Grants i) (layout : ExportLayout i.s.pc i.exports)
    (p : Pause i samples) (v : State) (ready : p.ownership v) : p.unwind v := by
  cases p with
  | registration _ _ q => exact can_cancel g layout q.layout ready.2.1.ready
  | pair _ _ r => exact can_cancel g layout r.layout ready.1.2.1.ready
  | selected _ _ r => exact can_cancel g layout r.layout ready.1.2.1.ready
  | single | singleSocket | pairSocket | selectedSocket => exact g.socket

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
