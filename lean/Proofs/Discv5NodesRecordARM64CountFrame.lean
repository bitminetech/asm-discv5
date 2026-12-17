import Proofs.Discv5NodesRecordMutation
import Proofs.Discv5NodesRecordARM64Counter
import Proofs.Discv5NodesRecordARM64Return

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {s u t : State}


theorem count_frame {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (keep : Retained l s u) (n : Address)
    (before : peerCount (reader u) l.lookup ≤ 16)
    (data : (reader u).word l.found.base = n) :
    let t := counted l s.pc n u
    Retained l s t ∧ RowFrame l (reader t) (reader u) ∧
    lookupAt (reader t) l.lookup = {lookupAt (reader u) l.lookup with found := n+1#64} := by
  intro t
  obtain ⟨updated,frame,perm⟩ := counted_effect v slot u s.pc n before data
  refine ⟨⟨fun a out => (frame a (fun h => out.state ⟨found_state v slot a h,.inr (.inr ⟨_,slot,.inl h⟩)⟩)).trans
    (keep.cells a out),fun a => (perm a).trans (keep.perm a)⟩,?_,updated⟩
  intro a _ away
  have same := frame a (fun h => away ⟨idx,slot,.inl h⟩)
  change t.mem.read8 a = u.mem.read8 a
  rw [Memory.read8,Memory.read8,same]

end Discv5.NodesRecord.ARM64
