import Proofs.Discv5NodesRecordStore
import Proofs.Discv5NodesRecordX86_64Large
import Proofs.Discv5OnAddNodeX86_64Readback

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode.X86_64 (load64)
open Discv5.OnAddNode (store_apart)
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

theorem store_effect (l : Layout) (m : Mem) (off : Nat) (fit : off+8 ≤ 24) (x : Address) :
    let t := m.writeSize .q (l.record.base + BitVec.ofNat 64 off) x
    Stored l m.read t.read off x ∧
    ∀ p, ¬l.record.Contains p → l.Valid → t.read p = m.read p := by
  intro t
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (load64 t l.record.base off).symm.trans (read_write_word m _ x)
  · intro j bound apart
    exact writeN_outside m _ _ x 8 (fun _ hi => store_apart fit hi bound apart)
  · intro p outside v
    exact writeN_outside m _ _ x 8 (fun i hi eq => outside (eq ▸ store_inside v fit hi))

end Discv5.NodesRecord.X86_64
