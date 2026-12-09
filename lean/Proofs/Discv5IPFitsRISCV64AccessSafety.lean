import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64RoundSafety

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem input_read_granted_is_granted {p : Placement} {s : Machine} {event : Event}
    (safe : EventInputReadGranted p s event) : EventGranted p s event := by
  cases event with
  | caller access =>
    refine ⟨?_, ?_⟩
    · intro a w read i fit
      obtain ⟨input, readable⟩ := safe.1 a w read i fit
      exact ⟨.inl input, readable⟩
    · intro a w write
      rw [safe.2] at write
      cases write
  | lan obs => exact safe
  | «prefix» obs => exact safe

theorem entry_events_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ event ∈ ([observed s base (siteAt 0)] ++ spillTrace p s base 13 (by decide)).map Event.caller,
      EventGranted p s event := by
  intro event belongs
  simp only [List.mem_map] at belongs
  obtain ⟨obs, present, rfl⟩ := belongs
  obtain ⟨writes, reads⟩ := entry_trace_data entry obs present
  refine ⟨?_, ?_⟩
  · intro a w read
    rw [reads] at read
    cases read
  · intro a w write i fit
    exact (writes a w write).2 i fit

theorem exit_events_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ event ∈ (exitTrace s base).map Event.caller, EventGranted p s event := by
  intro event belongs
  simp only [List.mem_map] at belongs
  obtain ⟨obs, present, rfl⟩ := belongs
  obtain ⟨reads, writes⟩ := exit_trace_data entry obs present
  refine ⟨?_, ?_⟩
  · intro a w read i fit
    obtain ⟨inside, readable⟩ := (reads a w read).2 i fit
    exact ⟨.inr inside, readable⟩
  · intro a w write
    rw [writes] at write
    cases write

end Discv5.IPFits.RISCV64
