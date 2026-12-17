import ImportedProofs.Discv5NodesRecord.ARM64Reject
import Proofs.Discv5NodesRecordResident

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline

/-- The record occupies 328 bytes. Only the three header words and the
    actual wire prefix overwrite the previous occupant of this buffer. -/
def afterCopy (l : Layout) (wire : ByteArray) (m : Memory) : Memory :=
  (preparedMemory l (BitVec.ofNat 64 wire.size) m).writeBytes (l.record.base + 24#64)
    (wire.data.toList.map UInt8.toBitVec)

def StageBytes {l : Layout} (d : Descriptor l) (s : State) (m : Memory) : Prop :=
  ∀ a, l.record.Contains a → m.read8 a = (afterCopy l d.wire s.mem).read8 a

theorem StageBytes.keep {l : Layout} {d : Descriptor l} {s : State} {m n : Memory}
    (prior : StageBytes d s m) (v : l.Valid)
    (same : ∀ a, l.workspace.Contains a → ¬l.view.Contains a → n.read8 a = m.read8 a) :
    StageBytes d s n := by
  intro a hit
  have byte : ResidentByte l a := .inl hit
  exact (same a (byte.workspace v) (byte.outside_view v)).trans (prior a hit)

end Discv5.NodesRecord.ARM64
