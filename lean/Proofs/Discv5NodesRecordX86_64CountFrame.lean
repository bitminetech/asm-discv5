import Proofs.Discv5NodesRecordMutation
import Proofs.Discv5NodesRecordX86_64Counter
import Proofs.Discv5NodesRecordX86_64Return

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode.X86_64 (reader)
open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {d : Descriptor l} {s u t : Cpu}


theorem count_frame {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (keep : Retained d s u) (n : Address)
    (before : peerCount (reader u) l.lookup ≤ 16)
    (data : (reader u).word l.found.base = n) :
    let t := counted l s.rip n u
    Retained d s t ∧ RowFrame l (reader t) (reader u) ∧
    lookupAt (reader t) l.lookup = {lookupAt (reader u) l.lookup with found := n+1#64} := by
  have effect := counted_effect v slot u s.rip n before data
  dsimp only at effect ⊢
  generalize counted l s.rip n u = after at effect ⊢
  obtain ⟨updated,frame⟩ := effect
  refine ⟨⟨fun a out => (frame a (fun h => out.state ⟨found_state v slot a h,.inr (.inr ⟨_,slot,.inl h⟩)⟩)).trans
    (keep.cells a out)⟩,?_,updated⟩
  intro a _ away
  have same := frame a (fun h => away ⟨idx,slot,.inl h⟩)
  exact same

end Discv5.NodesRecord.X86_64
