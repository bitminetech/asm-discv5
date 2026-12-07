import Proofs.Discv5NodeRemoveRISCV64Boundary
import Proofs.Discv5NodeRemoveRISCV64Trace

namespace Discv5.Requirements.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeRemove.RISCV64
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reference.NodeCount (slots slotSize slotAddress)
open Discv5.Reference.NodeRemove (promoted scan_index)

theorem trace_bound (place : Placement) (s : Machine) : (expectedTrace place s (nodeIndex place s)).length ≤ bound := by
  have middle := scanTrace_bound (pc s) (tableBase (place.mapping s) s)
    (slotAt (place.mapping (clear place s)) (tableBase (place.mapping s) s)) (initialBucket place s) 0 slots
  unfold expectedTrace
  dsimp only
  split
  · cases promoted (inputData place s) (nodeIndex place s) <;>
      simp only [prefixTrace, scanStartTrace, noAccess, finishTrace, Option.map_none,
        Option.map_some, List.length_append, List.length_cons, List.length_nil, List.length_map, bound] <;> omega
  · simp [prefixTrace, noAccess, bound]

theorem allowTableRead {place : Placement} {s : Machine} (entry : Entry place s)
    {i off width : Nat} (index : i < slots) (size : off + width ≤ slotSize) (widthOk : width = 1 ∨ width = 8) :
    Allowed place s (Access.read (slotAddress (tableBase (place.mapping s) s) i + BitVec.ofNat 64 off) width) := by
  have covered := tableSpan entry.call index size
  exact ⟨widthOk, .inr covered, fun j h => entry.call.env.platform.readGrant _ (.inr (covered j h))⟩

theorem allowTableWrite {place : Placement} {s : Machine} (entry : Entry place s)
    {i off width : Nat} (index : i < slots) (size : off + width ≤ slotSize) (widthOk : width = 1 ∨ width = 8) :
    Allowed place s (Access.write (slotAddress (tableBase (place.mapping s) s) i + BitVec.ofNat 64 off) width) := by
  have covered := tableSpan entry.call index size
  exact ⟨widthOk, covered, fun j h => entry.call.env.platform.writeGrant _ (covered j h)⟩

theorem allowScratchRead {place : Placement} {s : Machine} (entry : Entry place s)
    {off : Nat} (width : off + 8 ≤ 32) :
    Allowed place s (Access.read (scratch s + BitVec.ofNat 64 off) 8) := by
  have covered := contextSpan entry.call width
  exact ⟨.inr rfl, .inl covered, fun j h => entry.call.env.platform.readGrant _ (.inl (covered j h))⟩

theorem promotion_allowed {place : Placement} {s : Machine} (entry : Entry place s)
    (selected : Option Nat) (inside : ∀ i, selected = some i → i < slots) (access : Access)
    (member : access ∈ (finishTrace (pc s) (scratch s)
      (selected.map (slotAddress (tableBase (place.mapping s) s)))).filterMap Observation.data) :
    Allowed place s access := by
  cases selected with
  | none => simp [finishTrace, noAccess_empty, -List.mem_filterMap] at member
  | some i =>
    simp [finishTrace, noAccess_empty, observationAt, -List.mem_filterMap] at member
    have slot := inside i rfl
    rcases member with h | h | h | h | h <;> subst access
    · exact allowTableWrite entry slot (off := 104) (by decide) (.inl rfl)
    · exact allowTableWrite entry slot (off := 106) (by decide) (.inl rfl)
    · exact allowTableWrite entry slot (off := 107) (by decide) (.inl rfl)
    · exact allowScratchRead entry (off := 24) (by decide)
    · exact allowTableWrite entry slot (off := 128) (by decide) (.inr rfl)

theorem allowed_access {place : Placement} {s : Machine} (entry : Entry place s) (access : Access)
    (member : access ∈ (expectedTrace place s (nodeIndex place s)).filterMap Observation.data) :
    Allowed place s access := by
  unfold expectedTrace at member
  dsimp only at member
  rw [List.filterMap_append, List.mem_append] at member
  rcases member with header | body
  · simp [prefixTrace, noAccess_empty, observationAt, -List.mem_filterMap] at header
    rcases header with h | h | h <;> subst access
    all_goals rw [entry.call.selected]
    · exact allowTableRead entry entry.call.inside (off := 104) (by decide) (.inl rfl)
    · exact allowTableRead entry entry.call.inside (off := 105) (by decide) (.inl rfl)
    · exact allowTableWrite entry entry.call.inside (off := 104) (by decide) (.inl rfl)
  · by_cases h : initialMarker place s = 1#8
    · rw [if_pos h, List.filterMap_append, List.filterMap_append, List.mem_append, List.mem_append] at body
      rcases body with (header | rounds) | finish
      · have equal : access = .read (scratch s + 8#64) 8 := by
          simpa [scanStartTrace, noAccess_empty, observationAt, -List.mem_filterMap] using header
        subst access
        exact allowScratchRead entry (off := 8) (by decide)
      · obtain ⟨i, inside, mark | label | age⟩ := scanTrace_reads _ _ _ _ 0 slots (by simp) access rounds
        all_goals subst access
        · exact allowTableRead entry inside (off := 104) (by decide) (.inl rfl)
        · exact allowTableRead entry inside (off := 105) (by decide) (.inl rfl)
        · exact allowTableRead entry inside (off := 120) (by decide) (.inr rfl)
      · refine promotion_allowed entry (promoted (inputData place s) (nodeIndex place s)) ?_ _ finish
        intro i choice
        have memberEq := (initialMarker_eq entry.call).symm.trans h
        unfold promoted at choice
        dsimp only at choice
        simp only [memberEq, if_true] at choice
        exact scan_index choice
    · simp [h, noAccess_empty, -List.mem_filterMap] at body

end Discv5.Requirements.NodeRemove.RISCV64
