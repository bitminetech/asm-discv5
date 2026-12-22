import ImportedProofs.Secp256k1Sign.StepSavedHandlerRISCV64
import ImportedProofs.Secp256k1Sign.StepPeerHostRISCV64

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (stack stackPointer)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState readView readView_bytes)
open Crypto.RISCV64.SailPort (readValue_eight)

set_option maxRecDepth 48000
set_option maxHeartbeats 4900000

open Discv5.Step.RISCV64 (Entered HandlerFrame unread)
open Discv5.Reseed.RISCV64 (projectedMemory projected_read)
open Discv5.RecordChange.RISCV64 (projection)

variable {buf : OnDatagram.Buffers} {size n : Nat} {linkMode : Step.RISCV64.LinkLayout}
  {origin : Address} {l : Layout} {s : CPU} {history : History}
  {p : Placement} {linked : LinkedImage} {m t : Machine} {layout : TranslatedMemory}

attribute [local irreducible] Arm64.Memory.read8 projectedMemory

theorem peer_bytes {u : CPU} (mapped : VirtualState layout m u)
    (frame : PeerFrame l p m t) (q : Address)
    (apart : layout.observed q → ∀ b, layout.backing q = p.physical b → ¬Borrowed l b) :
    (projection layout t u).mem.read8 q = u.mem.read8 q := by
  change (projectedMemory layout t u.mem).read8 q = _
  by_cases seen : layout.observed q
  · rw [projected_read seen,← mapped.ram q seen,frame _ (apart seen)]
  · classical
    simp [projectedMemory,Arm64.Memory.read8,seen]

variable {P : BitVec 64 → Prop}

theorem Complete.resume {e : Entry l p (Step.RISCV64.invoke linkMode origin (.addNode l.wire) s).pc m linked}
    (h : Complete e history t)
    (entered : Entered linkMode origin buf (.addNode l.wire) size (Step.RISCV64.invoke linkMode origin (.addNode l.wire) s))
    (mapped : VirtualState layout m (Step.RISCV64.invoke linkMode origin (.addNode l.wire) s))
    (apart : ∀ q, unread P s n q → layout.observed q → ∀ b, layout.backing q = p.physical b → ¬Borrowed l b) :
    HandlerFrame P origin (.addNode l.wire) s (projection layout t (Step.RISCV64.invoke linkMode origin (.addNode l.wire) s)) n := by

  obtain ⟨_,pc,sp,regs⟩ := h.abi
  exact Step.RISCV64.saved_handler entered mapped pc sp regs
    fun q hq => peer_bytes mapped (peer_frame e h.frame) q (apart q hq)

end Discv5.OnAddNode.RISCV64
