import ImportedProofs.Secp256k1Sign.StepSavedHandlerARM64
import ImportedProofs.Secp256k1Sign.StepPeerHostARM64

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)


set_option maxRecDepth 48000
set_option maxHeartbeats 4900000

open Discv5.Step.ARM64 (Entered HandlerFrame unread)

variable {buf : OnDatagram.Buffers} {size n : Nat} {linkMode : Step.ARM64.LinkLayout}
  {origin : Address} {l : Layout} {s : State} {history : History}
  {images : Binding} {t : State}

variable {P : BitVec 64 → Prop}

theorem Complete.resume {e : Entry l (Step.ARM64.invoke linkMode origin (.addNode l.wire) s) images}
    (h : Complete e history t)
    (entered : Entered linkMode origin buf (.addNode l.wire) size (Step.ARM64.invoke linkMode origin (.addNode l.wire) s))
    (apart : ∀ q, unread P s n q → ¬Borrowed l q) :
    HandlerFrame P origin (.addNode l.wire) s t n := by

  obtain ⟨pc,sp,live,regs,_⟩ := h.abi
  exact Step.ARM64.saved_handler entered pc sp live regs
    fun q hq => read8_of_cell q (peer_frame e h.frame q (apart q hq))

end Discv5.OnAddNode.ARM64
