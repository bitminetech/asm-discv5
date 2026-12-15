import Proofs.Discv5ShellReceiveMacOSArm64PairIdleStage
import Proofs.Discv5ShellReceiveMacOSArm64PollPhysical

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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
variable {old : CancelState} {q : Queue} {origin due : Nat}


theorem returned_edits (h : Now.ReturnedFrame s t) (edits : ByteEdits) :
    Now.ReturnedFrame s (changeBytes edits t) := by
  refine ByteEdits.preserve (P := Now.ReturnedFrame s) h ?_
  intro u prev _ _
  exact ⟨prev.live,prev.stack,prev.status,prev.x19,prev.x20,prev.x21,prev.x22,
    prev.x23,prev.x24,prev.fp,prev.link,prev.pc⟩

theorem idle_code_edits {code : UInt64} (img : EventImage t.mem c.event (.idle code))
    (loaded : LoadedAt c t l) (output : IdleArea watch c) :
    EventImage (changeBytes l.writes t).mem c.event (.idle code) := by
  have kept (off : Nat) (fit : off+8 ≤ 24) :
      (changeBytes l.writes t).mem.read64 (c.event+BitVec.ofNat 64 off) =
        t.mem.read64 (c.event+BitVec.ofNat 64 off) := by
    apply same_word
    intro j hj
    apply loaded.support.outside
    intro m
    exact ((output.output _ (.inl m)).subspan off 8 fit) j hj rfl
  have size := kept 0 (by decide)
  rw [BitVec.add_zero] at size
  have kind := kept 8 (by decide)
  have code := kept 16 (by decide)
  exact ⟨size.trans img.1,kind.trans img.2.1,code.trans img.2.2⟩

theorem idle_edits {poll : PairPollResult due origin} {event : Event}
    (result : IdleResult poll event) (img : EventImage t.mem c.event event)
    (loaded : LoadedAt c t l) (output : IdleArea watch c) :
    EventImage (changeBytes l.writes t).mem c.event event := by
  cases result <;> exact idle_code_edits img loaded output

theorem GuardChoice.binder {k : Loader} {checks : List Contract} {samples : ClockSamples}
    (choice : GuardChoice c samples l k checks) : k.binder = l.binder := by
  rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
