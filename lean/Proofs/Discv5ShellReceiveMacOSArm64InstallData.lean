import Proofs.Discv5ShellReceiveMacOSArm64ThreadStage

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

def DataApart (a : Address) (o : Observation) :=
  (∀ p n, o.read = some (p,n) → Apart a p n) ∧ (∀ p n, o.write = some (p,n) → Apart a p n)

theorem DataApart.quiet {a pc : Address} : DataApart a ⟨pc,none,none⟩ := by
  simp [DataApart]

theorem DataApart.store {a pc p : Address} {n : Nat} (away : Apart a p n) :
    DataApart a ⟨pc,none,some (p,n)⟩ := by
  refine ⟨by simp,?_⟩
  intro _ _ eq; cases eq; exact away

theorem DataApart.load {a pc p : Address} {n : Nat} (away : Apart a p n) :
    DataApart a ⟨pc,some (p,n),none⟩ := by
  refine ⟨?_,by simp⟩
  intro _ _ eq; cases eq; exact away

theorem install_data {a : Address} (s : State) (frame : Apart a s.sp 272)
    (thread : Apart a (s.readReg64 .x0+8) 8) (i : Fin 11) :
    DataApart a (observe (installInstr i) (installState s i.val)) := by
  rcases i with ⟨n,hn⟩
  rcases installCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact DataApart.store (frame.subspan 256 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (frame.subspan 264 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (frame.subspan 232 16 (by decide))
  · exact DataApart.load thread
  · exact DataApart.store (frame.subspan 248 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store thread
  · exact DataApart.load (frame.subspan 224 4 (by decide))
  · exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
