import Proofs.Discv5ShellReceiveMacOSArm64Visit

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

theorem Invocation.cancel_visit {site : Service.Site n (.common .cancellationState)}
    {old : CancelState} {mode : UInt32} {ptr : Address}
    (h : Invocation c site s (.common (.cancelState mode ptr)) abi
      (setCancelReturn c.process s.mem ptr (cancelWord old)) tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c)
    (pointer : ptr = 0 ∨ ptr = c.sp+224) :
    Visit watch c site s (.common (.cancelState mode ptr)) abi
      (setCancelReturn c.process s.mem ptr (cancelWord old)) t l
      (fun dest reply => reply = setCancelReturn c.process dest.mem ptr (cancelWord old)) := by
  apply h.visit active current area
  · unfold setCancelReturn
    split
    · exact Changes.refl _ _
    · rename_i ne
      rw [pointer.resolve_left ne]
      apply (Changes.refl _ _).word
      intro j hj
      left
      refine ⟨224+j,by omega,?_⟩
      rw [BitVec.add_assoc,BitVec.ofNat_add]
      rfl
  intro writes supported dest mem
  rw [mem]
  by_cases null : ptr = 0
  · rw [null]
    rfl
  rw [pointer.resolve_left null]
  exact (Binding.cancel_reply _ _ _ _ _ (fun w m =>
    (area.data w.1 (.inl (supported w m))).1.subspan 224 4 (by decide))).symm

theorem Invocation.fixed_visit {value : Address}
    (h : Invocation c site s arg abi ⟨value,s.mem⟩ tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c site s arg abi ⟨value,s.mem⟩ t l
      (fun dest reply => reply.value = value ∧ reply.memory = dest.mem) :=
  h.visit active current area (Changes.refl _ _) (fun _ _ _ mem => ⟨rfl,mem.symm⟩)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
