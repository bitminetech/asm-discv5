import Proofs.Discv5NodesRecordSnapshot
namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Reader Inside window window_base window_inside)

variable {l : Layout} {i : Nat} {m n : Reader} (v : l.Valid) (slot : l.lookupIndex = some i)
include v slot

theorem Layout.found_byte {j : Nat} (hi : j < 8) :
    l.found.Contains (l.found.base + BitVec.ofNat 64 j) := by
  have valid := (Layout.lookup_writes v slot).1.1
  have fit : j < l.found.size := hi
  rw [Region.Contains,window_base valid fit]
  omega

theorem Layout.found_alignment : l.found.base.toNat % 8 = 0 := by
  obtain ⟨inside,base,_,_,aligned⟩ := Layout.lookup_bounds v slot
  have addr : l.found.base.toNat = l.lookup.toNat + 40 := by
    unfold found
    rw [← base]
    exact window_base inside.1 (by change 40 < 1848; decide)
  rw [addr]
  omega

theorem lookup_head (same : ∀ a, (l.lookupSlot i).Contains a → ¬LookupWrite l a →
    m.byte a = n.byte a) : m.node l.lookup = n.node l.lookup := by
  obtain ⟨inside,base,_⟩ := Layout.lookup_bounds v slot
  have headerBytes : m.Same n l.lookup 32 := by
    intro j hj
    have atSlot : j < (l.lookupSlot i).size := by change j < 1848; omega
    have bound : (l.lookup + BitVec.ofNat 64 j).toNat = l.lookup.toNat + j := by
      rw [← base]; exact window_base inside.1 atSlot
    apply same
    · rw [Region.Contains,base,bound]
      omega
    · rintro ⟨_,_,hit⟩
      have low (k : Nat) (hk : k < 1848) :
          (l.lookup + BitVec.ofNat 64 k).toNat = l.lookup.toNat + k := by
        rw [← base]; exact window_base inside.1 hk
      rcases hit with h|h
      · have ge : (l.lookup + BitVec.ofNat 64 40).toNat ≤ _ := h.1
        rw [low 40 (by decide),bound] at ge
        omega
      · have ge : (l.lookup + BitVec.ofNat 64 48).toNat ≤ _ := h.1
        rw [low 48 (by decide),bound] at ge
        omega
  exact headerBytes.node

theorem counted_lookup (before : peerCount n l.lookup ≤ 16)
    (same : ∀ a, (l.lookupSlot i).Contains a → ¬l.found.Contains a → m.byte a = n.byte a)
    (value : m.word l.found.base = n.word l.found.base + 1#64) :
    lookupAt m l.lookup = {lookupAt n l.lookup with found := (lookupAt n l.lookup).found + 1#64} := by
  obtain ⟨_,table,apart⟩ := Layout.lookup_writes v slot
  have head := lookup_head (m := m) (n := n) v slot
    (fun a h out => same a h (fun hit => out ⟨i,slot,.inl hit⟩))
  have body : m.Same n (l.lookup+48#64) 1800 := by
    intro j hj
    have fit : j < l.candidates.size := hj
    have hit : l.candidates.Contains (l.candidates.base + BitVec.ofNat 64 j) := by
      rw [Region.Contains,window_base table.1 fit]
      omega
    exact same _ (table.2 _ hit) (fun f => apart _ f hit)
  change m.word (l.lookup+40#64) = n.word (l.lookup+40#64) + 1#64 at value
  simp only [lookupAt,head,value,peers_preserved body before]

theorem inserted_lookup (same : ∀ a, (l.lookupSlot i).Contains a → ¬l.candidates.Contains a →
    m.byte a = n.byte a) :
    lookupAt m l.lookup = {lookupAt n l.lookup with active := peers m l.lookup} := by
  obtain ⟨found,_,apart⟩ := Layout.lookup_writes v slot
  have head := lookup_head (m := m) (n := n) v slot
    (fun a h out => same a h (fun hit => out ⟨i,slot,.inr hit⟩))
  have count : m.Same n (l.lookup+40#64) 8 := by
    intro j hj
    have hit := Layout.found_byte v slot hj
    exact same _ (found.2 _ hit) (apart _ hit)
  simp only [lookupAt,head,count.word]

end Discv5.NodesRecord
