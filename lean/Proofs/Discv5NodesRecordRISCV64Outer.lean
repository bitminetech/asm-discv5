import Proofs.Discv5NodesRecordRISCV64StageLoad
import Proofs.Discv5NodesRecordRISCV64FindAccess

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Copy.RISCV64 (LinuxBoundary CodeLoaded codeRegion)
open Discv5.NodeAdd.RISCV64 (copyPlacement copy_child_kept Kept)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite)

/-- A caller may vary its private stack, writable buffers and state without
changing the linked text or external register-independent memory. -/
def Outer (l : Layout) (p : Placement) (s t : Machine) : Prop :=
  ∀ a : Address, OuterByte l p a → (∀ b, (stack s).Contains b → a ≠ p.physical b) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

variable {l : Layout} {s t : Machine} {p : Placement} {base : Address}

theorem Retained.external (keep : Retained l p base s t) (h : HeaderEntry l p s base) :
    Outer l p s t := by
  intro a out sep
  exact (keep.cells a out).trans ((setup h.save).2.outside a
    (fun ⟨b,hit,alias⟩ => sep b hit alias))

end Discv5.NodesRecord.RISCV64
