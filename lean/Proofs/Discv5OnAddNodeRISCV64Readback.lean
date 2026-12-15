import Proofs.Discv5OnAddNodeReadback
import Proofs.Discv5NodeAddRISCV64Slot

noncomputable section

namespace Discv5.OnAddNode.RISCV64

open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (enrBase keyData decodedRecord recordData node_id_byte)

def atBase (m : LinuxMapping) (a : BitVec 64) : Octets :=
  fun i => m.byteAt (a + BitVec.ofNat 64 i)

theorem load32 (m : LinuxMapping) (a : BitVec 64) (off : Nat) :
    mappedBytes m (a + BitVec.ofNat 64 off) 4 = word32 (atBase m a) off := by
  simp only [word32, atBase, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp only [mappedBytes, BitVec.add_assoc, BitVec.add_zero]
  rfl

theorem load64 (m : LinuxMapping) (a : BitVec 64) (off : Nat) :
    mappedBytes m (a + BitVec.ofNat 64 off) 8 = word64 (atBase m a) off := by
  simp only [word64, atBase, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp only [mappedBytes, BitVec.add_assoc, BitVec.add_zero]
  rfl

variable {r : ENRDecode.CheckedRecord}

theorem field_view {m : LinuxMapping} {a : BitVec 64} (h : Published (atBase m a) r) :
    ENREndpoint.RISCV64.fields m a = fields r := by
  rw [← h.fields_eq, readFields, ← load64 m a 120, ← load32 m a 80, ← load64 m a 88,
    ← load64 m a 96, ← load64 m a 104, ← load64 m a 112]
  rfl

theorem sequence_view {m : LinuxMapping} {a : BitVec 64} (h : Published (atBase m a) r) :
    mappedBytes m (a + 72#64) 8 = BitVec.ofNat 64 r.record.seq.toNat :=
  (load64 m a 72).trans h.sequence_word

theorem decoded {p : Placement} {s : Machine} {wire : ByteArray}
    (h : Published (atBase (view p s) (enrBase s)) r) (size : r.publicKey.size = 33)
    (bytes : recordData p s = wire.data.toList) :
    decodedRecord p s r.record = routed wire r size := by
  have key : keyData p s = ⟨r.publicKey.data, size⟩ := by
    apply h.key_eq
    intro i hi
    simp [keyData, atBase, BitVec.ofNat_add, BitVec.add_assoc]
  have id := h.node_id (id := LogDistance.RISCV64.readNodeId (view p s) (enrBase s))
    (fun _ hi => node_id_byte _ _ hi)
  rw [decodedRecord, key, bytes, id]
  rfl

end Discv5.OnAddNode.RISCV64
