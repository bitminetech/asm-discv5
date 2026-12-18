import ImportedProofs.Discv5OnHandshake.PutAreas

namespace Discv5.OnHandshake
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {l : Layout} {d : SendMessage.Input} {i : Input}
  {r : Region} {a q : Word} {n j h : Nat}

theorem window_hit (w : Within ⟨a,n⟩ r)
    (hit : ∃ j < n, q = a + BitVec.ofNat 64 j) : r.Contains q := by
  obtain ⟨k,hk,rfl⟩ := hit
  exact put_inside w k hk

structure SlotWindows (l : Layout) (a : Word) : Prop where
  full : Within ⟨a,112⟩ l.stateArea
  first : Within ⟨a,32⟩ l.stateArea
  second : Within ⟨a+32,32⟩ l.stateArea
  prefixArea : Within ⟨a,64⟩ l.stateArea
  apart : (Region.mk a 32).Disjoint ⟨a+32,32⟩
  tail : ∀ off, 64 ≤ off → off ≤ 104 →
    Within ⟨a + BitVec.ofNat 64 off,8⟩ l.stateArea ∧
      (Region.mk a 64).Disjoint ⟨a + BitVec.ofNat 64 off,8⟩

theorem slot_windows (v : l.Valid d) (eq : a = (chosenSlot l i).base) :
    SlotWindows l a := by
  subst a
  have full := chosen_inside v i
  have start (n : Nat) (hn : 0 < n) (fit : n ≤ 112) :
      Within ⟨(chosenSlot l i).base,n⟩ l.stateArea := by
    have low := put_slot_part v i 0 n (by omega) hn
    simpa only [Layout.atOffset,BitVec.add_zero] using low
  have sep (n off bytes : Nat) (pos : 0 < n) (len : 0 < bytes)
      (before : n ≤ off) (fit : off+bytes ≤ 112) :
      (Region.mk (chosenSlot l i).base n).Disjoint
        ⟨(chosenSlot l i).base + BitVec.ofNat 64 off,bytes⟩ := by
    have away := offsets_apart (off := 0) (other := off) (size := bytes)
      full.1 (by omega : 0 + n ≤ off) fit pos len
    simpa only [Layout.atOffset,BitVec.add_zero] using away
  exact ⟨full,start 32 (by decide) (by decide),put_slot_part v i 32 32 (by decide) (by decide),
    start 64 (by decide) (by decide),sep 32 32 32 (by decide) (by decide) (by decide) (by decide),
    fun off lo hi => ⟨put_slot_part v i off 8 (by omega) (by decide),
      sep 64 off 8 (by decide) (by decide) lo (by omega)⟩⟩

end Discv5.OnHandshake
