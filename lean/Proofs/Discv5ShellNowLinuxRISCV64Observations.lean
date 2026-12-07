import Proofs.Discv5ShellNowLinuxRISCV64Determinism

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

private theorem fetchGrant {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot) :
    ∀ group ∈ (plainObservation (pc s) i).fetches, ∀ j < group.2,
      (code (pc s)).Contains (group.1 + BitVec.ofNat 64 j) ∧
      place.executable.executable (group.1 + BitVec.ofNat 64 j) := by
  intro group observed j within
  have span := covered_granules entry.codeExtent entry.codeAlignment (site_geometry i) observed
  exact ⟨span j within, entry.ram.fetchGrant _ (span j within)⟩

private theorem plainGrant {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot) :
    Granted place s (plainObservation (pc s) i) := by
  refine ⟨fetchGrant entry i, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  intro a w read
  cases read

private theorem dataGrant {place : Placement} {s : Machine} (entry : Entry place s) (i : Slot)
    (off : Nat) (bound : off + 8 ≤ 16) (align : off % 8 = 0) :
    Granted place s (plainObservation (pc s) i (some ((timespec (sp s)).base + BitVec.ofNat 64 off, 8))) := by
  refine ⟨fetchGrant entry i, ?_, fun _ h => (List.not_mem_nil h).elim⟩
  intro a w read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read).symm
  obtain ⟨loan, aligned⟩ := stackLoan entry off bound align
  exact ⟨rfl, aligned, loan, fun j fit => entry.ram.readGrant _ (loan j fit)⟩

private theorem clockGrant {place : Placement} {s : Machine} (entry : Entry place s) (c : ClockCompletion) :
    Granted place s (clockObservation (pc s) ⟨113, 1, (timespec (sp s)).base⟩ c) := by
  refine ⟨fetchGrant entry 4, ?_, ?_⟩
  · intro a w read
    cases read
  · intro a member
    obtain ⟨⟨index, _⟩, _, rfl⟩ := List.mem_map.mp member
    have inside := offset_in_region entry.stackExtent index.isLt
    exact ⟨inside, entry.ram.writeGrant _ inside⟩

private theorem offsetZeroGrant {place : Placement} {s : Machine} (entry : Entry place s) :
    Granted place s (plainObservation (pc s) 8 (some ((timespec (sp s)).base, 8))) := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    dataGrant entry 8 0 (by decide) (by decide)

theorem observations_granted {place : Placement} {s : Machine} (entry : Entry place s)
    (c : ClockCompletion) {e : Observation} (present : e ∈ programTrace (pc s) (sp s) c) :
    Granted place s e := by
  have parts := present
  cases h : c.reply <;>
   simp only [programTrace, prologueTrace, testTrace, returnTrace, bodyTrace, h, successTrace,
      List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at parts
  all_goals repeat' rcases parts with rfl | parts
  all_goals
    first
    | exact plainGrant entry _
    | exact clockGrant entry c
    | exact offsetZeroGrant entry
    | exact dataGrant entry 9 8 (by decide) (by decide)

theorem route_bound (base stack : Address) (c : ClockCompletion) :
    (programTrace base stack c).length ≤ 18 := by
  cases h : c.reply <;> simp [programTrace, prologueTrace, bodyTrace, testTrace, returnTrace, h, successTrace]

theorem route_call (base stack : Address) (c : ClockCompletion) :
    (programTrace base stack c).filterMap Observation.call = [⟨113, 1, (timespec stack).base⟩] := by
  cases h : c.reply <;>
    simp [programTrace, prologueTrace, bodyTrace, testTrace, returnTrace, h, successTrace,
      plainObservation, clockObservation]

theorem public_trace_exact {a b : Machine} {c d : ClockCompletion} (pub : PublicEq a b c d) :
    programTrace (pc a) (sp a) c = programTrace (pc b) (sp b) d := by
  have body : bodyTrace (pc b) (sp b) c = bodyTrace (pc b) (sp b) d := by
    have selected := pub.clock
    cases h : c.reply <;> cases j : d.reply <;>
      simp_all [bodyTrace, publicOperands]
  have writes : clockObservation (pc b) ⟨113, 1, (timespec (sp b)).base⟩ c =
      clockObservation (pc b) ⟨113, 1, (timespec (sp b)).base⟩ d := by
    unfold clockObservation
    have addresses (writes : List (Fin 16 × BitVec 8)) :
        (writes.map fun w => (timespec (sp b)).base + BitVec.ofNat 64 w.1.val) =
        (writes.map Prod.fst).map (fun i => (timespec (sp b)).base + BitVec.ofNat 64 i.val) := by
      simp only [List.map_map, Function.comp_def]
    simp only [addresses, pub.kernelWrites]
  rw [pub.entry, pub.stack]
  simp only [programTrace, body, writes]

theorem public_result {a b : Machine} {c d : ClockCompletion} (pub : PublicEq a b c d) :
    reference c.reply = reference d.reply := by
  have same := pub.clock
  cases h : c.reply <;> cases j : d.reply <;> simp_all [reference, publicOperands]

end Discv5.ShellNow.LinuxRISCV64
