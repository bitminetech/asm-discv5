import ImportedProofs.Secp256k1Sign.StepCursor
import ImportedProofs.Secp256k1Sign.StepRecord
import ImportedProofs.Secp256k1Sign.StepDatagram

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

open EthLibPacket.Networking.Discv5 (NodeId)
open RecordBuild.Change (EventData)
variable {stop : Word} {es : List Event} {e : Event} {load : Word → Word}

theorem Cursor.kind (h : Cursor m a stop b p n (e :: es)) :
    word b (p+8) = BitVec.ofNat 64 e.kind ∧ e.start = p := by
  rw [h.head.1]
  exact ⟨(BitVec.ofNat_toNat 64 (word b (p+8))).symm,rfl⟩

theorem Cursor.restrict (h : Cursor m a stop b p n (e :: es)) (view : WordView m load a n) :
    WordView m load a e.size := by
  have fit := h.head.2.2.2.1
  exact fun k hk => view k (by omega)

theorem Cursor.record (h : Cursor m a stop b p n (e :: es)) (view : WordView m load a n)
    (kind : e.kind = 4 ∨ e.kind = 5) :
    EventData m load a (request b e.start e.kind) ∧ (request b e.start e.kind).extent ≤ e.size := by
  obtain ⟨_,_,_,_,valid,data⟩ := h.head
  obtain ⟨tag,start⟩ := h.kind
  rw [start]
  rcases kind with four|five
  · rw [four] at tag valid ⊢
    exact endpoint_data data (h.restrict view) tag valid
  · rw [five] at tag valid ⊢
    exact entry_data data (h.restrict view) tag valid

theorem Cursor.incoming {buf : OnDatagram.Buffers} {node : NodeId}
    (h : Cursor m buf.event stop b p n (e :: es)) (kind : e.kind = 1)
    (id : ∀ k : Fin 32, window m (buf.state+72) k.val = node[k].toBitVec) :
    (datagram b e.start node).Valid ∧ OnDatagram.Encoded buf (datagram b e.start node) m := by
  obtain ⟨_,_,_,_,valid,data⟩ := h.head
  rw [kind] at valid
  rw [h.kind.2]
  exact datagram_data data valid id

theorem Cursor.lookup (h : Cursor m a stop b p n (e :: es)) (kind : e.kind = 3) :
    48 ≤ e.size ∧ ∀ j : Fin 32,
      window m (a + 16) j.val = (Step.bytes b (e.start+16) 32)[j].toBitVec := by
  obtain ⟨_,_,_,_,valid,data⟩ := h.head
  rw [kind] at valid
  have fit : 48 ≤ e.size := of_decide_eq_true valid
  refine ⟨fit,?_⟩
  intro j
  rw [h.kind.2]
  exact (data.slice 16 j.val (by omega)).trans (by simp [Step.bytes])

def wire (b : Stream) (p : Nat) : ByteArray :=
  ⟨(Step.bytes b (p+24) (word b (p+16)).toNat).toArray⟩

theorem Cursor.add_node (h : Cursor m a stop b p n (e :: es)) (kind : e.kind = 2)
    (view : WordView m load a n) :
    let bs := wire b e.start
    (load (a+16)).toNat = bs.size ∧ 24 + bs.size ≤ e.size ∧
    ∀ i (hi : i < bs.size), window m (a+24) i = bs[i].toBitVec := by
  obtain ⟨_,_,_,_,valid,data⟩ := h.head
  rw [kind] at valid
  simp only [body,Bool.and_eq_true,decide_eq_true_eq] at valid
  rw [h.kind.2]
  have size : (wire b p).size = (word b (p+16)).toNat := by simp [wire,ByteArray.size]
  refine ⟨(congrArg BitVec.toNat (data.load (h.restrict view) 16 (by omega) (by decide))).trans
    size.symm,by omega,?_⟩
  intro j hj
  change j < (wire b p).size at hj
  have small := hj
  rw [size] at small
  change _ = ((Step.bytes b (p+24) (word b (p+16)).toNat)[j]'small).toBitVec
  exact (data.slice 24 j (by omega)).trans (by simp [Step.bytes])

end Discv5.Step
