import ImportedProofs.Discv5RequestDispatch.Protected

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {m n : Memory} {j : Nat}

theorem table_inside (v : l.Valid i) : Within (requestTable l) l.stateArea :=
  offset_within v.state.1 (by change 233136+4864 ≤ 245392; decide) (by decide)

theorem inside_table (v : l.Valid i) (fit : j < 32) :
    Within (record l j) (requestTable l) := by
  have sub := offset_within (table_inside v).1 (off := 152*j) (n := 152)
    (by change 152*j+152 ≤ 4864; omega) (by decide)
  have eq : atOffset (requestTable l) (152*j) 152 = record l j := by
    simp only [record,atOffset,requestTable,BitVec.add_assoc,← BitVec.ofNat_add]
  exact eq ▸ sub

theorem counter_inside (v : l.Valid i) : Within (requestCounter l) l.stateArea :=
  offset_within v.state.1 (by change 176+8 ≤ 245392; decide) (by decide)

theorem seq_inside (v : l.Valid i) : Within (sequence l) l.stateArea :=
  offset_within v.state.1 (by change 104+8 ≤ 245392; decide) (by decide)

theorem record_succ (l : Layout) (j : Nat) :
    (record l (j+1)).base = (record l j).base + 152 := by
  simp only [record,atOffset,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem record_nonzero (v : l.Valid i) (fit : j < 32) : (record l j).base ≠ 0 := by
  have eq : (record l j).base.toNat = l.stateArea.base.toNat + (233136+152*j) :=
    offset_nat (n := 152) v.state.1 (by change 233136+152*j+152 ≤ 245392; omega) (by decide)
  intro h
  rw [h] at eq
  simp at eq
  omega

theorem table_stable (v : l.Valid i) (out : Functional l i m n) :
    SameBytes m n (requestTable l) ∧ SameBytes m n (requestCounter l) ∧ SameBytes m n (sequence l) := by
  have len : l.stateArea.bytes = 245392 := rfl
  exact ⟨NodesPack.session_frame v out.state (table_inside v)
      (disjoint_flip (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)))
      (disjoint_flip (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))),
    NodesPack.session_frame v out.state (counter_inside v)
      (disjoint_flip (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)))
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)),
    NodesPack.session_frame v out.state (seq_inside v)
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))⟩

theorem node_same (h : SameBytes m n (record l j)) (node : Node m (record l j).base i) :
    Node n (record l j).base i := by
  refine ⟨h.initial_bytes (by change i.peer.toList.length ≤ 152; simp) node.peer,?_⟩
  intro k
  have eq := h.octet (72+k.val) (by change 72+k.val < 152; omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact eq.trans (node.endpoint k)

def marker (m : Memory) (l : Layout) (j : Nat) := m.read8 ((record l j).base+124)
def wireAt (m : Memory) (l : Layout) (j : Nat) := readSlot m l (record l j).base

theorem marker_same (h : SameBytes m n (record l j)) : marker n l j = marker m l j :=
  h.octet 124 (by change 124 < 152; decide)

theorem wire_same (h : SameBytes m n (record l j)) (seq : SameBytes m n (sequence l))
    (fit : (m.read8 ((record l j).base+136)).toNat ≤ 3) :
    wireAt n l j = wireAt m l j := by
  let q := (record l j).base
  have id : n.read64 (q+104) = m.read64 (q+104) := h.word 104 (by change 104+8 ≤ 152; decide)
  have kind : n.read8 (q+125) = m.read8 (q+125) := h.octet 125 (by change 125 < 152; decide)
  have count : n.read8 (q+136) = m.read8 (q+136) := h.octet 136 (by change 136 < 152; decide)
  have epoch : n.read64 (l.state+104) = m.read64 (l.state+104) := seq.first (Nat.le_refl 8)
  have table : tableAt n q = tableAt m q := by
    unfold tableAt
    rw [count]
    apply List.map_congr_left
    intro k hk
    have bound := List.mem_range.mp hk
    change (m.read8 (q+136)).toNat ≤ 3 at fit
    have lo := h.octet (140+2*k) (by change 140+2*k < 152; omega)
    have hi := h.octet (140+2*k+1) (by change 140+2*k+1 < 152; omega)
    rw [BitVec.ofNat_add (140+2*k) 1,← BitVec.add_assoc] at hi
    exact congrArg₂ (fun a b : BitVec 8 => a ++ b) hi lo
  change readSlot n l q = readSlot m l q
  unfold readSlot
  rw [id,kind,epoch,table]

end Discv5.RequestDispatch
