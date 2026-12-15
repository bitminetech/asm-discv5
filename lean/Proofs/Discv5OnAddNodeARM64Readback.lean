import Proofs.Discv5OnAddNodeReadback
import Proofs.Discv5NodeAddARM64Identifiers

namespace Discv5.OnAddNode.ARM64

open Arm64
open Discv5.NodeAdd.ARM64 (enrBase keyData decodedRecord recordData node_id_at)

def atBase (m : Memory) (a : BitVec 64) : Octets :=
  fun i => m.read8 (a + BitVec.ofNat 64 i)

theorem load32 (m : Memory) (a : BitVec 64) (off : Nat) :
    m.read32 (a + BitVec.ofNat 64 off) = word32 (atBase m a) off := by
  simp only [word32, atBase, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

theorem load64 (m : Memory) (a : BitVec 64) (off : Nat) :
    m.read64 (a + BitVec.ofNat 64 off) = word64 (atBase m a) off := by
  simp only [word64, atBase, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

variable {r : ENRDecode.CheckedRecord}

theorem field_view {m : Memory} {a : BitVec 64} (h : Published (atBase m a) r) :
    ENREndpoint.ARM64.fields m a = fields r := by
  rw [← h.fields_eq, readFields, ← load64 m a 120, ← load32 m a 80, ← load64 m a 88,
    ← load64 m a 96, ← load64 m a 104, ← load64 m a 112]
  rfl

theorem sequence_view {m : Memory} {a : BitVec 64} (h : Published (atBase m a) r) :
    m.read64 (a + 72#64) = BitVec.ofNat 64 r.record.seq.toNat :=
  (load64 m a 72).trans h.sequence_word

theorem decoded {s : State} {wire : ByteArray}
    (h : Published (atBase s.mem (enrBase s)) r) (size : r.publicKey.size = 33)
    (bytes : recordData s = wire.data.toList) :
    decodedRecord s r.record = routed wire r size := by
  have key : keyData s = ⟨r.publicKey.data, size⟩ := by
    apply h.key_eq
    intro i hi
    simp [keyData, atBase, BitVec.ofNat_add, BitVec.add_assoc]
  have id := h.node_id (id := LogDistance.ARM64.readNodeId s.mem (enrBase s))
    (fun _ hi => node_id_at _ _ hi)
  rw [decodedRecord, key, bytes, id]
  rfl

end Discv5.OnAddNode.ARM64
