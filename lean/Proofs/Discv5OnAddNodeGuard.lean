import Proofs.Discv5OnAddNodeLayout
import Reference.Discv5OnAddNode

namespace Discv5.OnAddNode
open Discv5.Baseline

def Layout.lengthWord (l : Layout) : Address := BitVec.ofNat 64 l.wire.size

theorem Layout.length_byte {l : Layout} (v : l.Valid) {i : Nat} (hi : i < 8) :
    l.event.Contains (l.event.base + 16#64 + BitVec.ofNat 64 i) := by
  change l.event.Contains (l.event.base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have room := v.eventRoom
  have off := window_base v.eventValid (off := 16+i) (by omega)
  rw [Region.Contains,off]; omega

theorem Layout.length_address {l : Layout} (v : l.Valid) :
    (l.event.base + 16#64).toNat % 8 = 0 := by
  have align := v.eventAligned
  have room := v.eventRoom
  change (l.event.base + BitVec.ofNat 64 16).toNat % 8 = 0
  rw [window_base v.eventValid (by omega)]; omega

theorem Layout.oversized {l : Layout} (v : l.Valid) (large : 300 < l.wire.size) :
    300 < l.lengthWord.toNat ∧ ∀ dec ver table, reference dec ver table l.wire = .omit := by
  constructor
  · rw [lengthWord,source_count v]; exact large
  · intro dec ver table
    simp [reference,selected,large]

end Discv5.OnAddNode
