import Proofs.Discv5OnAddNodeReadback
import Proofs.Discv5NodeAddX86_64Identifiers

namespace Discv5.OnAddNode.X86_64

open X86
open Discv5.NodeAdd.X86_64 (enrBase keyData decodedRecord recordData node_id_at)

def atBase (m : Mem) (a : BitVec 64) : Octets :=
  fun i => m.read (a + BitVec.ofNat 64 i)

theorem load32 (m : Mem) (a : BitVec 64) (off : Nat) :
    (m.readSize .d (a + BitVec.ofNat 64 off)).setWidth 32 = word32 (atBase m a) off := by
  simp only [word32, atBase, BitVec.ofNat_add, ← BitVec.add_assoc]
  change (m.readN (a + BitVec.ofNat 64 off) 4).setWidth 32 = _
  simp only [Mem.readN, BitVec.add_assoc, BitVec.add_zero]
  simp only [Val]
  rw [show ((0 : BitVec 64) <<< 8) = 0#64 by rfl, BitVec.zero_or,
    pack_low, pack_low, pack_low,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  rfl

theorem load64 (m : Mem) (a : BitVec 64) (off : Nat) :
    m.readSize .q (a + BitVec.ofNat 64 off) = word64 (atBase m a) off := by
  simp only [word64, atBase, BitVec.ofNat_add, ← BitVec.add_assoc]
  change m.readN (a + BitVec.ofNat 64 off) 8 = _
  simp only [Mem.readN, BitVec.add_assoc, BitVec.add_zero]
  simp only [Val]
  rw [show ((0 : BitVec 64) <<< 8) = 0#64 by rfl, BitVec.zero_or,
    pack_low, pack_low, pack_low, pack_low, pack_low, pack_low, pack_low, BitVec.setWidth_eq]
  rfl

variable {r : ENRDecode.CheckedRecord}

theorem field_view {m : Mem} {a : BitVec 64} (h : Published (atBase m a) r) :
    ENREndpoint.X86_64.fields m a = fields r := by
  rw [← h.fields_eq, readFields, ← load64 m a 120, ← load32 m a 80, ← load64 m a 88,
    ← load64 m a 96, ← load64 m a 104, ← load64 m a 112]
  rfl

theorem sequence_view {m : Mem} {a : BitVec 64} (h : Published (atBase m a) r) :
    m.readSize .q (a + 72#64) = BitVec.ofNat 64 r.record.seq.toNat :=
  (load64 m a 72).trans h.sequence_word

theorem decoded {s : Cpu} {wire : ByteArray}
    (h : Published (atBase s.mem (enrBase s)) r) (size : r.publicKey.size = 33)
    (bytes : recordData s = wire.data.toList) :
    decodedRecord s r.record = routed wire r size := by
  have key : keyData s = ⟨r.publicKey.data, size⟩ := by
    apply h.key_eq
    intro i hi
    simp [keyData, atBase, BitVec.ofNat_add, BitVec.add_assoc]
  have id := h.node_id (id := LogDistance.X86_64.readNodeId s.mem (enrBase s))
    (fun _ hi => node_id_at _ _ hi)
  rw [decodedRecord, key, bytes, id]
  rfl

end Discv5.OnAddNode.X86_64
