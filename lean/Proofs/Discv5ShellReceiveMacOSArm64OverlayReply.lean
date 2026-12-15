import Proofs.Discv5ShellReceiveMacOSArm64BindingWrites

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

namespace Binding

theorem timebase_reply (edits : ByteEdits) (m : Memory) (p : Address) (n d : BitVec 32)
    (safe : ∀ w ∈ edits, Apart w.1 p 8) :
    timebaseReturn (overlay edits m) p n d = replyWith edits (timebaseReturn m p n d) := by
  have lo : ∀ w ∈ edits, Apart w.1 p 4 := fun w hw j hj => safe w hw j (by omega)
  have hi : ∀ w ∈ edits, Apart w.1 (p+4) 4 := fun w hw => (safe w hw).subspan 4 4 (by decide)
  simp only [timebaseReturn,replyWith,overlay_dword edits p n m lo,
    overlay_dword edits (p+4) d _ hi]

theorem cancel_reply (edits : ByteEdits) (m : Memory) (p : Address) (old : UInt32)
    (process : ProcessView) (safe : ∀ w ∈ edits, Apart w.1 p 4) :
    setCancelReturn process (overlay edits m) p old =
      replyWith edits (setCancelReturn process m p old) := by
  unfold setCancelReturn
  split
  · rfl
  · rw [overlay_dword edits _ _ _ safe]
    rfl

end Binding

end Discv5.ShellReceive.MacOS.ARM64
