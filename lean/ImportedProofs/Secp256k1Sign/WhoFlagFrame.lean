import ImportedProofs.Secp256k1Sign.WhoFlagged
import ImportedProofs.Secp256k1Sign.WhoCachePublic

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside)
open Discv5.SessionFind (search qualifies)

set_option maxHeartbeats 2200000
set_option maxRecDepth 34000
variable {i k : Input}

theorem CachePublic.lookup (h : CachePublic i k) (n start : Nat) (bound : start + n ≤ 256) :
    search (fun b => (i.send.sessions b).slot) i.send.idByte i.send.endpointByte start n =
      search (fun b => (k.send.sessions b).slot) k.send.idByte k.send.endpointByte start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have lt : start < 256 := by omega
    have eq := h.markers start lt
    have same : qualifies i.send.idByte i.send.endpointByte (i.send.sessions start).slot =
        qualifies k.send.idByte k.send.endpointByte (k.send.sessions start).slot := by
      by_cases zero : (i.send.sessions start).slot.marker = 0#64
      · simp [qualifies,← eq,zero]
      · have live := h.live start lt zero
        exact SessionPut.qualifies_congr _ _ _ _ _ _ eq live.id live.endpoint h.id h.endpoint
    simp only [search,same]
    split
    · rfl
    · exact ih (start + 1) (by omega)

theorem CachePublic.selection (h : CachePublic i k) : selected i = selected k := by
  unfold selected SessionPut.selected SessionFind.reference
  simp only [SessionFind.slotCount]
  rw [h.lookup 256 0 (by decide)]
  split
  · rfl
  · exact SessionPut.oldest_congr_bounded _ _ h.markers 256 0 0 (by decide) (by decide)

theorem CachePublic.chosen (h : CachePublic i k) : (chosenSlot i).base = (chosenSlot k).base := by
  change i.layout.state + BitVec.ofNat 64 (200112 + 112*selected i) =
    k.layout.state + BitVec.ofNat 64 (200112 + 112*selected k)
  rw [h.state,h.selection]

theorem held_delta {q base : Address} (off : ¬held i q)
    (inside : ∀ b < 8, held i (base + BitVec.ofNat 64 b)) : 8 ≤ (q - base).toNat := by
  by_contra small
  have hit := inside (q - base).toNat (by omega)
  rw [BitVec.ofNat_toNat,show base + (q - base).setWidth 64 = q by bv_omega] at hit
  exact off hit

theorem flagged_frame (valid : i.layout.Valid i.send) (m : Memory) (q : Address) (off : ¬held i q) :
    (flagged i m).cells q = m.cells q := by
  have slot := chosen_inside valid
  have room := valid.room
  have flag := SendMessage.offset_within (off := 1232) (n := 8) valid.scratch.1 (by omega) (by decide)
  unfold flagged withCounter
  apply Eq.trans (write64_cells_outside _ _ _ _ (held_delta off ?_))
  · apply write64_cells_outside
    apply held_delta off
    intro b hb
    have hit := caller_region_contains_offset _ slot.1 (104+b) (by change 104+b < 112;omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at hit
    exact .inl (slot.2 _ hit)
  · intro b hb
    rw [flag_base]
    exact .inr (flag.2 _ (caller_region_contains_offset _ flag.1 b hb))

theorem actions_free (valid : i.layout.Valid i.send) {q : Address} (hit : i.layout.actions.Contains q) :
    ¬held i q := fun a => a.elim (fun b => valid.stateActions q ⟨b,hit⟩)
      (fun b => valid.scratchActions q ⟨b,hit⟩)

end Discv5.OnWhoareyou
