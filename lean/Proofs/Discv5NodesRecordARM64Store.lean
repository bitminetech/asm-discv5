import Proofs.Discv5NodesRecordStore
import Proofs.Discv5NodesRecordARM64Large
import Proofs.Discv5OnAddNodeARM64Readback

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode.ARM64 (load64)
open Discv5.OnAddNode (store_apart)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

theorem store_effect (l : Layout) (m : Memory) (off : Nat) (fit : off+8 ≤ 24) (x : Address) :
    let t := m.write64 (l.record.base + BitVec.ofNat 64 off) x
    Stored l m.read8 t.read8 off x ∧
    (∀ p, ¬l.record.Contains p → l.Valid → t.cells p = m.cells p) ∧
    ∀ p, t.perm p = m.perm p := by
  intro t
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact (load64 t l.record.base off).symm.trans (read64_write64 m _ x)
  · intro j bound apart
    have eq : t.cells (l.record.base + BitVec.ofNat 64 j) = m.cells (l.record.base + BitVec.ofNat 64 j) := by
      unfold t
      rw [write64_bytes]
      apply writeBytes_outside
      rintro ⟨i,hi,eq⟩
      exact store_apart fit hi bound apart eq
    rw [recordView,recordView,Memory.read8,Memory.read8,eq]
  · intro p outside v
    unfold t
    rw [write64_bytes]
    apply writeBytes_outside
    rintro ⟨i,hi,rfl⟩
    exact outside (store_inside v fit hi)
  · intro p
    unfold t
    rw [write64_bytes,writeBytes_perm]

end Discv5.NodesRecord.ARM64
