import Proofs.Discv5ShellReceiveMacOSArm64DatagramCall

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


theorem LoadedAt.site_loaded (current : LoadedAt c s l) (area : LoadArea watch c)
    (i : Service.Site n op) :
    SiteLoaded c s i l.binder l.writes (l.flags i.image.pointerSlot) :=
  ⟨fun w m => area.code _ (current.support w m) ⟨n,i.fits⟩,current.table _ i.member⟩

theorem LoadedAt.support_after (current : LoadedAt c s l) (i : Service.Site n op) :
    Binding.Supported (c.base-Linked.base) c.sp (l.advance c i.image).writes :=
  current.support.step i.member _ _ (fun lazy => ((current.table _ i.member).mapping lazy).lazySlot)

theorem sender_length {edits : ByteEdits} (area : LoadArea watch c)
    (supported : Binding.Supported (c.base-Linked.base) c.sp edits) (s : State) :
    (Binding.overlay edits s.mem).read32 (c.sp+192) = s.mem.read32 (c.sp+192) := by
  rw [← Binding.edited_memory]
  have byte (j : Nat) (hj : j < 4) :
      (changeBytes edits s).mem.read8 (c.sp+192+BitVec.ofNat 64 j) =
        s.mem.read8 (c.sp+192+BitVec.ofNat 64 j) := by
    unfold Memory.read8
    rw [supported.outside s (a := c.sp+192+BitVec.ofNat 64 j) (fun m => ((area.data _ (.inl m)).1.subspan 192 4 (by decide)) j hj rfl)]
  simp only [Memory.read32]
  rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
