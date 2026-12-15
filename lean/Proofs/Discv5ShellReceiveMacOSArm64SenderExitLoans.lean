import Proofs.Discv5ShellReceiveMacOSArm64SenderEdits
import Proofs.Discv5ShellReceiveMacOSArm64IdleData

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


open Discv5.ShellNow.ARM64.System (Loaded)
open Discv5.ENREndpoint.ARM64 (allPerm_same canRead_same read32_same)

theorem LoadedAt.exit_image (h : LoadedAt c t l) (area : LoadArea watch c)
    (image : Loaded Linked.words c.base t.mem) :
    Loaded Linked.words c.base (changeBytes l.writes t).mem := by
  intro i
  obtain ⟨align,exec,word⟩ := image i
  have kept (k : Nat) (hk : k < 4) :
      (changeBytes l.writes t).mem.cells (sitePC c.base i.val + BitVec.ofNat 64 k) =
        t.mem.cells (sitePC c.base i.val + BitVec.ofNat 64 k) :=
    h.support.outside _ (fun m => area.code _ m i k hk rfl)
  exact ⟨align,(allPerm_same _ _ _ kept).trans exec,(read32_same _ kept).trans word⟩

theorem LoadedAt.exit_loans (h : LoadedAt c t l) (area : LoadArea watch c)
    (stack : t.sp = c.sp) (a : OutputLoans c.base t) :
    OutputLoans c.base (changeBytes l.writes t) := by
  obtain ⟨_,sp,_,regs⟩ := exit_fields t l.writes
  constructor
  · rw [regs]; exact a.separate
  · rw [regs,Memory.canWrite,changed_perm];exact a.writable
  · rw [regs];exact a.nonWrapping
  · rw [State.spAligned,sp];exact a.aligned
  · intro i
    rw [sp]
    refine (canRead_same _ _ ?_).trans (a.saved i)
    intro j hj
    apply h.support.outside
    intro m
    have frame := (area.data _ (.inl m)).1
    rw [← stack] at frame
    exact (frame.subspan (8*i.val) 8 (by have := i.isLt;omega)) j hj rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
