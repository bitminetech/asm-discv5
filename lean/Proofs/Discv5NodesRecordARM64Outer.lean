import Proofs.Discv5NodesRecordARM64StageLoad
import Proofs.Discv5NodesRecordARM64FindAccess

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in stack read32_agrees)

/-- A caller may vary its private stack, writable buffers and state without
changing the linked text or external register-independent memory. -/
def Outer (l : Layout) (s t : State) : Prop :=
  ∀ a, Outside l a → ¬l.stack.Contains a → t.mem.cells a = s.mem.cells a

variable {l : Layout} {s t : State}

theorem Retained.external (keep : Retained l s t) (v : l.Valid) (h : HeaderEntry l s) :
    Outer l s t := keep.outer v h

theorem Reads.loan {r : Region} {m n : Memory} (reads : Reads m n) (grant : ReadLoan m r) :
    ReadLoan n r := fun a hit => reads _ _ (grant a hit)

theorem Retained.write {r : Region} (keep : Retained l s t) (grant : WriteLoan s.mem r) :
    WriteLoan t.mem r := by
  intro a hit
  rw [Memory.canWrite,same_grant keep.perm]
  exact grant a hit

end Discv5.NodesRecord.ARM64
