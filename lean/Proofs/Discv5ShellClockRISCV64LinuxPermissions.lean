import Proofs.Discv5ShellClockRISCV64LinuxCompose

namespace Discv5.ShellClock.RISCV64.Linux

set_option linter.unusedSimpArgs false

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

private theorem callerFetch {p : Placement} {s : Machine} (e : Entry p s) (i : Slot) :
    ∀ group ∈ (observedFrom (pc s) (frame (sp s)).base (destination s) i).fetches, ∀ j < group.2,
      (code (pc s)).Contains (group.1 + BitVec.ofNat 64 j) ∧
        p.imageView.executable (group.1 + BitVec.ofNat 64 j) := by
  intro group seen j fit
  have contained := covered_granules e.codeExtent e.alignment (site_geometry i) seen j fit
  exact ⟨contained, e.boundary.execGrant _ (Or.inl contained)⟩

private theorem slotPartition (i : Slot) :
    (∃ j : Fin 7, i = spillSlot j.val (by omega)) ∨
    (∃ j : Fin 7, i = reloadSlot j.val (by omega)) ∨ i = 12 ∨
      (i = 0 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 29 ∨ i = 30) := by
  revert i
  decide +kernel

theorem callerGranted {p : Placement} {s : Machine} (e : Entry p s) (i : Slot) :
    Granted p s (publicEvent (pc s) (sp s) (destination s) i) := by
  refine ⟨callerFetch e i, ?_, ?_, fun _ impossible => (List.not_mem_nil impossible).elim⟩
  all_goals
    rcases slotPartition i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | plain
  · intro a w read
    simp only [observedFrom, spillShape] at read
    cases read
  · intro a w read
    have both : ((frame (sp s)).base + BitVec.ofNat 64 (spillOffset j), 8) = (a, w) := by
      apply Option.some.inj
      simpa only [observedFrom, reloadShape, spillImmediate] using read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
    obtain ⟨loan, align⟩ := spillLoan e j
    exact ⟨rfl, align, loan, fun k inside => e.boundary.readGrant _ (Or.inl (loan k inside))⟩
  · intro a w read
    cases read
  · intro a w read
    rcases plain with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases read
  · intro a w write
    have both : ((frame (sp s)).base + BitVec.ofNat 64 (spillOffset j), 8) = (a, w) := by
      apply Option.some.inj
      simpa only [observedFrom, spillShape, spillImmediate, beq_self_eq_true, if_true] using write
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
    obtain ⟨loan, align⟩ := spillLoan e j
    exact ⟨rfl, align, Or.inl loan, fun k inside => e.boundary.writeGrant _ (Or.inl (loan k inside))⟩
  · intro a w write
    simp only [observedFrom, reloadShape] at write
    cases write
  · intro a w write
    have both : (destination s, 8) = (a, w) := by
      apply Option.some.inj
      change some (destination s + 0#64, 8) = some (a,w) at write
      simpa only [BitVec.add_zero] using write
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
    exact ⟨rfl, e.outputAlignment, Or.inr (firstTickWord e),
      fun k inside => e.boundary.writeGrant _ (Or.inr (Or.inr (firstTickWord e k inside)))⟩
  · intro a w write
    rcases plain with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases write

theorem randomGranted {p : Placement} {s : Machine} (e : Entry p s) (r : RandomReply) :
    Granted p s (.user (observeRandom (pc s) (destination s) r)) := by
  refine ⟨callerFetch e syscallSlot, ?_, ?_, ?_⟩
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h
  · intro a member
    obtain ⟨j, index, rfl⟩ := List.mem_map.mp member
    have limit := List.mem_range.mp index
    have within := r.bytesBounded
    have first := entropy_in_tick e j (by omega)
    have valid : (entropy (destination s)).Valid := by
      have ex := e.tickExtent
      change (destination s).toNat + 40 ≤ 2^64 at ex
      change ((destination s) + 8#64).toNat + 32 ≤ 2^64
      rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨offset_in_region valid (by change j < 32; omega),
      e.boundary.writeGrant _ (Or.inr (Or.inr first))⟩

theorem scheduledGranted {p : Placement} {s : Machine} (e : Entry p s)
    (c : Discv5.ShellNow.LinuxRISCV64.ClockCompletion) (r : RandomReply)
    (child : ∀ event ∈ Discv5.ShellNow.LinuxRISCV64.programTrace (nestedBase (pc s)) (frame (sp s)).base c,
      Granted p s (.nested event))
    {event : Observation} (member : event ∈ programTrace s c r) : Granted p s event := by
  simp only [programTrace, List.mem_append, or_assoc] at member
  rcases member with early | call | nested | body | suffix
  · simp only [prologueTrace, List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at early
    rcases early with rfl | spills | rfl | rfl
    · exact callerGranted e _
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp spills
      exact callerGranted e _
    · exact callerGranted e _
    · exact callerGranted e _
  · cases List.mem_singleton.mp call
    exact callerGranted e _
  · obtain ⟨inside, seen, rfl⟩ := List.mem_map.mp nested
    exact child inside seen
  · simp only [bodyTrace, List.mem_cons] at body
    rcases body with rfl | tail
    · exact callerGranted e _
    · split at tail
      · exact (List.not_mem_nil tail).elim
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at tail
        rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | last
        all_goals try first | exact callerGranted e _ | exact randomGranted e r
        split at last
        · cases List.mem_singleton.mp last
          exact callerGranted e _
        · exact (List.not_mem_nil last).elim
  · simp only [epilogueTrace, List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at suffix
    rcases suffix with rfl | loads | rfl | rfl
    · exact callerGranted e _
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp loads
      exact callerGranted e _
    · exact callerGranted e _
    · exact callerGranted e _

end Discv5.ShellClock.RISCV64.Linux
