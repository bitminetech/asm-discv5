import Proofs.Discv5NodesRecordX86_64StageLoad
import Proofs.Discv5NodesRecordX86_64FindAccess

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (Grants code)
open Discv5.Bucket.X86_64 (offset_in)

/-- A caller may vary its private stack, writable buffers and state without
changing the linked text or external register-independent memory. -/
def Outer (l : Layout) (s t : Cpu) : Prop :=
  ∀ a, Outside l a → ¬l.stack.Contains a → t.mem.read a = s.mem.read a

variable {l : Layout} {d : Descriptor l} {s t : Cpu}

theorem Retained.external (keep : Retained d s t) (v : l.Valid) (h : HeaderEntry l s) :
    Outer l s t := keep.outer v h

end Discv5.NodesRecord.X86_64
