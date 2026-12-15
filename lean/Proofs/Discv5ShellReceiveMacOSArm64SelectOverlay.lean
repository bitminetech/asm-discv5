import Proofs.Discv5ShellReceiveMacOSArm64ToSelectStage
import Proofs.Discv5ShellReceiveMacOSArm64SelectReply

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

variable {origin due : Nat} {result : SelectCompletion due origin} {writes : ByteEdits}

theorem SetImage.edited {m : Memory} (image : SetImage m p x.toNat y.toNat)
    (heap : BitmapArea watch c p x y) (supported : Binding.Supported (c.base-Linked.base) c.sp writes) :
    SetImage (Binding.overlay writes m) p x.toNat y.toNat := by
  intro fd fit
  have eq : readSet (Binding.overlay writes m) p (fd/32) = readSet m p (fd/32) := by
    apply Discv5.ENREndpoint.ARM64.read32_same
    intro i hi
    apply (loader_changes supported m).cells
    intro z
    exact ((heap.data _ (.inl z)).subspan (4*(fd/32)) 4 (by unfold bitmapBytes;omega)) i hi rfl
  rw [readBit,eq]
  exact image fd fit

theorem select_overlay (m : Memory) (area : LoadArea watch c) (heap : BitmapArea watch c p x y)
    (supported : Binding.Supported (c.base-Linked.base) c.sp writes)
    (r : SelectCompletion due origin) :
    Binding.overlay writes (selectedMem c m p x y r) =
      selectedMem c (Binding.overlay writes m) p x y r := by
  have copy (fd timer : Bool) :
      (Binding.overlay writes m).writeBytes p (selectedBytes x y fd timer) =
        Binding.overlay writes (m.writeBytes p (selectedBytes x y fd timer)) := by
    apply overlay_payload
    rw [selectedBytes,List.length_map,List.length_range]
    exact fun w hw => heap.data _ (.inl (supported w hw))
  cases r with
  | error err _ => exact (Binding.overlay_dword _ _ _ _ (fun w h => (area.data _ (.inl (supported w h))).2)).symm
  | socket timer => exact (copy true timer).symm
  | queue => exact (copy false true).symm
  | pending | canceled | allocationError => rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
