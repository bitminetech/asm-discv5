import Models.Discv5NodeAddARM64Boundary
import Proofs.Discv5ByteEqual

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.LogDistance.ARM64 (idWord readNodeId)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

private theorem lane_cases (n : Nat) (fit : n<8) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega

private theorem reverse_lane (value : Address) {i : Nat} (fit : i<8) :
    (rev64 value).extractLsb' (8*(7-i)) 8 = value.extractLsb' (8*i) 8 := by
  rcases lane_cases i fit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold rev64 <;>
    repeat' first
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_eq_self]
    <;> rfl

private theorem read_lane (m : Memory) (base : Address) {i : Nat} (fit : i<8) :
    (m.read64 base).extractLsb' (8*i) 8 = m.read8 (base+BitVec.ofNat 64 i) := by
  rcases lane_cases i fit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Memory.read64 <;>
    repeat' first
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_eq_self]
    <;> rfl

theorem node_id_at (m : Memory) (base : Address) {i : Nat} (fit : i<32) :
    idBytes (readNodeId m base) i = m.read8 (base+BitVec.ofNat 64 i) := by
  let group := i/8
  let lane := i%8
  have laneFit : lane<8 := Nat.mod_lt _ (by decide)
  have idx : i=8*group+lane := (Nat.mod_add_div i 8).symm.trans (Nat.add_comm _ _)
  have choices : group=0 ∨ group=1 ∨ group=2 ∨ group=3 := by omega
  have extracts : (readNodeId m base).extractLsb' (8*(31-i)) 8 =
      (idWord m base group).extractLsb' (8*(7-lane)) 8 := by
    unfold readNodeId
    rcases choices with h | h | h | h
    · rw [h]
      rw [BitVec.extractLsb'_append_eq_of_le (by omega : 192≤8*(31-i))]
      rw [show 8*(31-i)-192=8*(7-lane) by omega]
    · rw [h]
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤192),
        BitVec.extractLsb'_append_eq_of_le (by omega : 128≤8*(31-i))]
      rw [show 8*(31-i)-128=8*(7-lane) by omega]
    · rw [h]
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤192),
        BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤128),
        BitVec.extractLsb'_append_eq_of_le (by omega : 64≤8*(31-i))]
      rw [show 8*(31-i)-64=8*(7-lane) by omega]
    · rw [h]
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤192),
        BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤128),
        BitVec.extractLsb'_append_eq_of_add_le (by omega : 8*(31-i)+8≤64)]
      rw [show 8*(31-i)=8*(7-lane) by omega]
  unfold idBytes
  rw [extracts,idWord,reverse_lane _ laneFit,read_lane _ _ laneFit,
    BitVec.add_assoc,← BitVec.ofNat_add,← idx]

theorem bytes_id_injective {a b : NodeId} (same : ∀ i<32, idBytes a i = idBytes b i) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  let i := 31-bit/8
  let k := bit%8
  have range : i<32 := by dsimp [i]; omega
  have narrow : k<8 := Nat.mod_lt _ (by decide)
  have index : 8*(31-i)+k = bit := by
    dsimp [i,k]
    omega
  have observe := congrArg (fun byte : BitVec 8 => byte.getLsbD k) (same i range)
  simp only [idBytes,BitVec.getLsbD_extractLsb',narrow,decide_true,Bool.true_and,index] at observe
  exact observe

theorem self_id {s : State} {m : Memory}
    (left : ∀ i<32, m.read8 (stateBase s+72#64+BitVec.ofNat 64 i) =
      s.mem.read8 (stateBase s+72#64+BitVec.ofNat 64 i))
    (right : ∀ i<32, m.read8 (enrBase s+BitVec.ofNat 64 i) = s.mem.read8 (enrBase s+BitVec.ofNat 64 i)) :
    (∀ i<32, m.read8 (stateBase s+72#64+BitVec.ofNat 64 i) = m.read8 (enrBase s+BitVec.ofNat 64 i)) ↔
      (view s).localId = readNodeId s.mem (enrBase s) := by
  constructor
  · intro bytes
    apply bytes_id_injective
    intro i fit
    change idBytes (readNodeId s.mem (stateBase s+72#64)) i = idBytes (readNodeId s.mem (enrBase s)) i
    rw [node_id_at _ _ fit,node_id_at _ _ fit,← left i fit,← right i fit]
    exact bytes i fit
  · intro matching i fit
    change readNodeId s.mem (stateBase s+72#64) = readNodeId s.mem (enrBase s) at matching
    rw [left i fit,right i fit,← node_id_at _ _ fit,← node_id_at _ _ fit,matching]

end Discv5.NodeAdd.ARM64
