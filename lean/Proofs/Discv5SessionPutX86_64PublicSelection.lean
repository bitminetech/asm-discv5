import Proofs.Discv5SessionPutX86_64LoadedReplay
import Proofs.Discv5SessionPutSelectionCongr
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionFind
open Discv5.SessionPut
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem search_occupied_congr (a b : Nat → Slot) (id ep id0 ep0 : Nat → BitVec 8)
    (ha : ∀ k < 256, (a k).marker = (b k).marker ∧
      ((a k).marker ≠ 0#64 → ∀ i < 32, (a k).identifier i = (b k).identifier i) ∧
      ((a k).marker ≠ 0#64 → ∀ i < 32, (a k).endpoint i = (b k).endpoint i))
    (hid : ∀ i < 32, id i = id0 i) (hep : ∀ i < 32, ep i = ep0 i)
    (n start : Nat) (bounds : start + n ≤ 256) :
    search a id ep start n = search b id0 ep0 start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have hk : start < 256 := by omega
    obtain ⟨hm, hi, he⟩ := ha start hk
    have q : qualifies id ep (a start) = qualifies id0 ep0 (b start) := by
      by_cases empty : (a start).marker = 0#64
      · simp [qualifies, empty, ← hm]
      · exact qualifies_congr id ep id0 ep0 (a start) (b start) hm (hi empty) (he empty) hid hep
    simp only [search, q]
    split
    · rfl
    · exact ih (start + 1) (by omega)

theorem selected_occupied_congr (a b : Nat → Slot) (id ep id0 ep0 : Nat → BitVec 8)
    (ha : ∀ k < 256, (a k).marker = (b k).marker ∧
      ((a k).marker ≠ 0#64 → ∀ i < 32, (a k).identifier i = (b k).identifier i) ∧
      ((a k).marker ≠ 0#64 → ∀ i < 32, (a k).endpoint i = (b k).endpoint i))
    (hid : ∀ i < 32, id i = id0 i) (hep : ∀ i < 32, ep i = ep0 i) :
    selected a id ep = selected b id0 ep0 := by
  unfold selected reference
  simp only [slotCount]
  rw [search_occupied_congr a b id ep id0 ep0 ha hid hep 256 0 (by omega)]
  split
  · rfl
  · exact oldest_congr_bounded a b (fun k hk => (ha k hk).1) 256 0 0 (by omega) (by omega)

theorem public_selected_address (a b : Cpu) (pubEq : PublicInputs a b) :
    selectedAddress a = selectedAddress b := by
  unfold selectedAddress
  rw [pubEq.table]
  apply congrArg
  exact selected_occupied_congr _ _ _ _ _ _
    (fun k hk => ⟨pubEq.markers k hk, pubEq.identifier k hk, pubEq.recordEndpoint k hk⟩)
    pubEq.request pubEq.endpointBytes

end Discv5.SessionPut.X86_64
