import Proofs.Discv5SetEndpointARM64SecondRaw
import Proofs.Discv5SetEndpointARM64CheckedRun

namespace Discv5.SetEndpoint.ARM64

open Arm64

private theorem known_raw {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64) :
    ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
        (rawUpdate (Discv5.EntrySet.ARM64.oldEntries s)
          (Discv5.EntrySet.ARM64.oldByte s s.mem) (requestedEntries s)).bytes slot off := by
  by_cases zero : port s = 0#64
  · have writes : requestedEntries s = [addressRow s v6] := by
      cases v6
      · change family s = 4#64 at known
        simp [requestedEntries, known, zero, abiIPv4Entries, ipv4_entries, addressRow]
      · change family s = 6#64 at known
        simp [requestedEntries, known, zero, abiIPv6Entries, ipv6_entries, addressRow]
    obtain ⟨u, _, complete, bytes⟩ := zero_raw_execution entry v6 known zero
    have same := (completed_unique entry done complete).1
    rw [same, writes]
    exact bytes
  · have writes : requestedEntries s = [addressRow s v6, portRow s v6] := by
      cases v6
      · change family s = 4#64 at known
        simp [requestedEntries, known, zero, abiIPv4Entries, ipv4_entries, addressRow, portRow]
      · change family s = 6#64 at known
        simp [requestedEntries, known, zero, abiIPv6Entries, ipv6_entries, addressRow, portRow]
    obtain ⟨u, _, complete, bytes⟩ := positive_raw_execution entry v6 known zero
    have same := (completed_unique entry done complete).1
    rw [same, writes]
    exact bytes

/-- Every completed ARM64 execution matches all bytes in the slot table,
including padding, inactive slots, and partial failures. -/
theorem raw_completed {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) :
    ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.ARM64.oldByte s t.mem slot off =
        (rawUpdate (Discv5.EntrySet.ARM64.oldEntries s)
          (Discv5.EntrySet.ARM64.oldByte s s.mem) (requestedEntries s)).bytes slot off := by
  by_cases four : family s = 4#64
  · exact known_raw entry done false four
  · by_cases six : family s = 6#64
    · exact known_raw entry done true six
    · intro slot fit off inside
      have unchanged := (unknown_table_unchanged entry four six done).2
      have cell := unchanged _ (slot_in_table entry fit inside)
      simp only [requestedEntries, four, six, if_false, rawUpdate, List.foldl_nil]
      unfold Discv5.EntrySet.ARM64.oldByte Arm64.Memory.read8
      rw [cell]

end Discv5.SetEndpoint.ARM64
