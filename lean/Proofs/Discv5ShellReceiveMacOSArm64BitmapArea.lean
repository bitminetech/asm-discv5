import Proofs.Discv5ShellReceiveMacOSArm64NoSetPhysical
import Proofs.Discv5ShellReceiveMacOSArm64SetRun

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


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

structure BitmapArea (watch : Address → Prop) (c : Context) (p : Address) (x y : BitVec 32) : Prop where
  data : ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → Apart a p (bitmapBytes x y)
  keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ setWrites c p x y a)

theorem LoadedAt.bitmap (h : LoadedAt c s l) (heap : BitmapArea watch c p x y)
    (mem : Changes (setWrites c p x y) s.mem t.mem) : LoadedAt c t l := by
  refine ⟨h.table.frame ?_ mem,h.support⟩
  exact fun j m => heap.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)

def setAllocationChecks (c : Context) (old : CancelState) (abi : SetABI)
    (p : Address) (x y : BitVec 32) :=
  allocationChecks c old abi (selectWords x.toNat y.toNat)
    (fun dest reply => reply = allocateSetReturn c.process dest.mem (some p) (bitmapBytes x y) 0)

theorem set_allocation_overlay {writes : ByteEdits} (heap : BitmapArea watch c p x y)
    (supported : Binding.Supported (c.base-Linked.base) c.sp writes) (m : Memory) :
    Binding.replyWith writes (allocateSetReturn c.process m (some p) (bitmapBytes x y) 0) =
      allocateSetReturn c.process (Binding.overlay writes m) (some p) (bitmapBytes x y) 0 := by
  refine congrArg (ServiceReturn.mk p) (overlay_payload m p (List.replicate (bitmapBytes x y) 0) ?_).symm
  rw [List.length_replicate]
  exact fun w hw => heap.data _ (.inl (supported w hw))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
