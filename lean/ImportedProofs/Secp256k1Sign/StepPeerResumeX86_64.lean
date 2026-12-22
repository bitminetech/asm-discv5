import ImportedProofs.Secp256k1Sign.StepSavedHandlerX86_64
import ImportedProofs.Secp256k1Sign.StepPeerHostX86_64

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)


set_option maxRecDepth 48000
set_option maxHeartbeats 4900000

open Discv5.Step.X86_64 (Entered HandlerFrame unread)

variable {buf : OnDatagram.Buffers} {size n : Nat} {linkMode : Step.X86_64.LinkLayout}
  {origin : Address} {l : Layout} {s : Cpu} {history : History}
  {mode : LinkLayout} {t : Cpu}

variable {P : BitVec 64 → Prop}

theorem Complete.resume {e : Entry l (Step.X86_64.invoke linkMode origin (.addNode l.wire) s) mode}
    (h : Complete e history t)
    (entered : Entered linkMode origin buf (.addNode l.wire) size (Step.X86_64.invoke linkMode origin (.addNode l.wire) s))
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (apart : ∀ q, unread P s n q → ¬Borrowed l q) :
    HandlerFrame P origin (.addNode l.wire) s t n := by

  obtain ⟨pc,sp,live,regs,_⟩ := h.abi
  exact Step.X86_64.saved_handler entered pc sp live regs off
    fun q hq => peer_frame e h.frame q (apart q hq)

end Discv5.OnAddNode.X86_64
