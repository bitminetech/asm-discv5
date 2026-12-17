import ImportedProofs.Discv5RequestStart.Plan

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

/-- Complete record after allocation. The 104-byte node and reserved
    bytes are specified even where the network encoding ignores them. -/
structure RecordImage (m n : Memory) (q : Word) (a : Args) (id deadline : Word)
    (nonce : Nat → BitVec 8) : Prop where
  node : ∀ k < 104, n.read8 (q+BitVec.ofNat 64 k) = m.read8 (a.node+BitVec.ofNat 64 k)
  identifier : n.read64 (q+104) = id
  challenge : ∀ k < 12, n.read8 (q+112+BitVec.ofNat 64 k) = nonce k
  waiting : n.read8 (q+124) = 1
  kind : n.read8 (q+125) = a.kind.setWidth 8
  purpose : n.read8 (q+126) = a.kind.extractLsb' 8 8
  lookup : n.read8 (q+127) = a.kind.extractLsb' 16 8
  expires : n.read64 (q+128) = deadline
  count : n.read8 (q+136) = a.count.setWidth 8
  reserved : ∀ k, 137 ≤ k → k < 140 → n.read8 (q+BitVec.ofNat 64 k) = 0
  pairs : ∀ k < 6, n.read8 (q+BitVec.ofNat 64 (140+k)) = a.distances.extractLsb' (8*k) 8
  tail : ∀ k, 146 ≤ k → k < 152 → n.read8 (q+BitVec.ofNat 64 k) = 0

variable {a : Args} {m n : Memory} {l : Layout} {i : Input} {q id deadline : Word}
  {nonce : Nat → BitVec 8}

theorem RecordImage.destination (h : RecordImage m n q a id deadline nonce) (src : Node m a.node i) :
    Node n q i := by
  constructor
  · intro k hk
    simp only [Vector.length_toList] at hk
    exact (h.node k (by omega)).trans (src.peer k (by simpa using hk))
  · intro k
    have eq := h.node (72+k.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at eq
    exact eq.trans (src.endpoint k)

theorem pair_extract (x : Word) (k : Nat) :
    (x.extractLsb' (8*(2*k+1)) 8 ++ x.extractLsb' (8*(2*k)) 8) = x.extractLsb' (16*k) 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  by_cases small : j < 8
  · simp [small,show j < 16 by omega]
    congr 1
    omega
  · simp [small,show j < 16 by omega,show j-8 < 8 by omega]
    congr 1
    omega

theorem RecordImage.payload (h : RecordImage m n q a id deadline nonce) (ok : a.Valid) :
    tableAt n q = a.pairs := by
  have count : (a.count.setWidth 8).toNat = a.count.toNat := by
    unfold Args.Valid at ok
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  unfold tableAt Args.pairs
  rw [h.count,count]
  apply List.map_congr_left
  intro k hk
  have fit := List.mem_range.mp hk
  unfold Args.Valid at ok
  have high := h.pairs (2*k+1) (by omega)
  have low := h.pairs (2*k) (by omega)
  rw [← Nat.add_assoc,BitVec.ofNat_add _ 1,← BitVec.add_assoc] at high
  exact (congrArg₂ (fun x y : BitVec 8 => x ++ y) high low).trans (pair_extract _ _)

theorem RecordImage.request (h : RecordImage m n q a (next l m) deadline nonce) (ok : a.Valid)
    (epoch : n.read64 (l.state+104) = m.read64 (l.state+104)) :
    readSlot n l q = message l a m := by
  unfold readSlot
  rw [h.identifier,h.kind,epoch,h.payload ok]
  rfl

end Discv5.RequestStart
