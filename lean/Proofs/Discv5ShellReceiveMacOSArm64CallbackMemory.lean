import Proofs.Discv5ShellReceiveMacOSArm64ReturnMemory
import Proofs.Discv5ShellReceiveMacOSArm64CallbackAudit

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


theorem callback_keeps (load : CallbackLoad watch (context i.s i.exports i.process) u l) {a : Address} (ha : watch a) :
    KeepsAll i a (callbackChecks (context i.s i.exports i.process) u q bitmap free release) := by
  have err := (load.area.data a (.inr ha)).2
  have close : Keeps i a (closeCheck (callbackContext (context i.s i.exports i.process) u.sp)
      (UInt32.ofBitVec (timerFD q)) (u.readReg64 .lr) release.close release.result) := by
    apply expects_keeps
    intro v reply _ ok
    subst reply
    exact word_outside _ _ err
  unfold callbackChecks
  dsimp only
  split
  · exact .cons close .nil
  refine FrameList.cons ?_ (.cons close .nil)
  apply expects_keeps
  intro v reply _ ok
  subst reply
  exact word_outside _ _ err

def CallbackSafety (watch : Address → Prop) (i : Input) (l : Loader) (s : State)
    (xs : List Observation) (events : List Binding.Event) (t : State) :=
  (∀ a, watch a → t.mem.cells a = s.mem.cells a) ∧
  ∀ hidden : Address → Prop, (∀ a, hidden a → watch a) →
    ∀ edits, Confined hidden edits → ∀ other, Aligned (Binding.PublicEvent hidden) events other →
      ∃ v, Binding.Run i.s.pc (i.s.readReg64 .lr) l.binder i.exports (changeBytes edits s) xs other v ∧ PrivateDifference hidden t v

theorem callback_safety {start finish : State} {path : List Observation} {events : List Binding.Event}
    (layout : ExportLayout i.s.pc i.exports) (loader : ExternalPC i.s.pc l.binder)
    (load : CallbackLoad watch (context i.s i.exports i.process) u l)
    (h : Guarded (SafeAccess watch) (SafeBoundary watch i.s.pc)
      (LinkedStep i.s.pc (i.s.readReg64 .lr)) (Perform i.s.pc i.exports)
      (Binding.ResolveEvent i.s.pc l.binder i.exports) start path events finish
      (callbackChecks (context i.s i.exports i.process) u q bitmap free release)) : CallbackSafety watch i l start path events finish := by
  constructor
  · intro a ha
    exact (frame_rules (i := i) (l := l) layout loader ha).guarded h (callback_keeps load ha)
  intro hidden inside edits ok other same
  obtain ⟨writes,safe,changed⟩ :=
    (Binding.private_simulation i.s.pc (i.s.readReg64 .lr) l.binder i.exports).run h.run
      (fun o m a ha => h.readsWrites o m a (inside a ha))
      (fun e m a ha => h.effects e m a (inside a ha)) same ok
  exact ⟨_,changed,private_difference safe _⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
