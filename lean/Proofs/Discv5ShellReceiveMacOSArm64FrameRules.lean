import Proofs.Discv5ShellReceiveMacOSArm64Coverage
import Proofs.Discv5ShellReceiveMacOSGuardedFrame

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

open Discv5.Bucket.ARM64 (write64_outside)

def readAt (a : Address) (s : State) := s.mem.cells a

variable {a : Address} {watch : Address → Prop}

theorem frame_rules (layout : ExportLayout i.s.pc i.exports)
    (loader : ExternalPC i.s.pc l.binder) (ha : watch a) :
    FrameRules (readAt a) (SafeAccess watch) (SafeBoundary watch i.s.pc)
      (LinkedStep i.s.pc (i.s.readReg64 .lr)) (Perform i.s.pc i.exports)
      (Binding.ResolveEvent i.s.pc l.binder i.exports) := by
  refine ⟨Binding.rules loader layout,?_,?_⟩
  · intro u o v step safe
    exact step.frame (safe a ha).2.2
  intro u b ys v path bound
  obtain ⟨j,p⟩ := b
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := path
  have slot := (bound a ha).1
  apply write64_outside u.mem _ _ _
  rintro ⟨k,hk,eq⟩
  exact slot k hk eq.symm

theorem loaded_frame_rules (load : LoadGrants watch i l) (ha : watch a) :
    FrameRules (readAt a) (SafeAccess watch) (SafeBoundary watch i.s.pc)
      (LinkedStep i.s.pc (i.s.readReg64 .lr)) (Perform i.s.pc i.exports)
      (Binding.ResolveEvent i.s.pc l.binder i.exports) :=
  frame_rules load.layout load.binder ha

abbrev Keeps (i : Input) (a : Address) := FrameCheck (readAt a) (Perform i.s.pc i.exports)
abbrev KeepsAll (i : Input) (a : Address) := FrameList (readAt a) (Perform i.s.pc i.exports)

theorem expects_keeps {stack link : Address} {effect : State → ServiceReturn → Prop}
    (frame : ∀ u reply, request op u = arg → effect u reply → reply.memory.cells a = u.mem.cells a) :
    Keeps i a (expects op arg stack link abi effect) := by
  intro u act ys v ok run
  obtain ⟨requestEq,reply,rfl,effect⟩ := ok
  cases run with
  | native => exact frame _ _ requestEq effect

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
