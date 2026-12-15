import Proofs.Discv5ShellReceiveMacOSArm64SenderChildStage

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


open Discv5.ShellEndpoint.ARM64 (input output)
open Discv5.ShellReceive (eventCapacity)
open Discv5.ShellSockaddr.ARM64 (Within)

theorem LoadedAt.event_write (h : LoadedAt c s l) (a : ReceiveArea watch c)
    (mem : ∀ p, ¬Within c.event eventCapacity p → t.mem.cells p = s.mem.cells p)
    (perm : ∀ p, t.mem.perm p = s.mem.perm p) : LoadedAt c t l := by
  refine ⟨h.table.move (keep := fun p => ¬receiveWrite c p)
    (fun j m => a.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)) ?_ ?_,h.support⟩
  · intro p away
    exact changed_cell _ (mem p (fun w => away (.inr w)))
  · intro test p n
    rw [changed_perm,changed_perm]
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,perm,ih]

theorem LoadedAt.endpoint (h : LoadedAt c s l) (a : ReceiveArea watch c)
    (args : Action.endpoint (input s) (output s) s.sp = endpointAction c)
    (frame : Discv5.ShellEndpoint.ARM64.Frame s t) : LoadedAt c t l := by
  have addr : output s = c.event+16 := (Action.endpoint.inj args).2.1
  refine h.event_write a ?_ frame.2
  intro p away
  apply frame.1
  rw [addr]
  exact fun m => away (Discv5.ENREndpoint.ARM64.slice_inside (first := 16) (by decide) m)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
