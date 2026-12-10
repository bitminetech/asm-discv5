import Proofs.Discv5SetEndpointARM64PublicUDP
import Proofs.Discv5SetEndpointARM64PublicZero
import Proofs.Discv5SetEndpointARM64CheckedRun

namespace Discv5.SetEndpoint.ARM64

open Arm64

/-- The public interface includes addresses, table keys, family, port, and
the return address; endpoint address and table value bytes remain private. -/
theorem same_public_trace {s u t v : State} {left right : List Event}
    (es : Entry s) (eu : Entry u) (same : SamePublic s u)
    (first : Completed s t left) (second : Completed u v right) : left = right := by
  by_cases four : family s = 4#64
  · have other : family u = 4#64 := same.family.symm.trans four
    by_cases zero : port s = 0#64
    · have otherZero : port u = 0#64 := same.port.symm.trans zero
      exact zero_public_trace es eu same.inputs false four other zero otherZero first second
    · have otherNonzero : port u ≠ 0#64 := fun h => zero (same.port.trans h)
      exact positive_public_trace es eu same.inputs false four other same.port zero otherNonzero first second
  · by_cases six : family s = 6#64
    · have other : family u = 6#64 := same.family.symm.trans six
      by_cases zero : port s = 0#64
      · have otherZero : port u = 0#64 := same.port.symm.trans zero
        exact zero_public_trace es eu same.inputs true six other zero otherZero first second
      · have otherNonzero : port u ≠ 0#64 := fun h => zero (same.port.trans h)
        exact positive_public_trace es eu same.inputs true six other same.port zero otherNonzero first second
    · have otherFour : family u ≠ 4#64 := fun h => four (same.family.trans h)
      have otherSix : family u ≠ 6#64 := fun h => six (same.family.trans h)
      exact unknown_public_trace es eu same.inputs.pc same.inputs.sp same.inputs.endpointPointer
        four six otherFour otherSix first second

theorem same_public_timing {s u t v : State} {left right : List Event}
    (charge : Event → Nat) (es : Entry s) (eu : Entry u) (same : SamePublic s u)
    (first : Completed s t left) (second : Completed u v right) :
    publicCost charge left = publicCost charge right :=
  congrArg (publicCost charge) (same_public_trace es eu same first second)

private theorem known_public_status {s u t v : State} {left right : List Event}
    (es : Entry s) (eu : Entry u) (same : SamePublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64)
    (uf : family u = if v6 then 6#64 else 4#64)
    (first : Completed s t left) (second : Completed u v right) :
    t.readReg64 .x0 = v.readReg64 .x0 := by
  have rs := (checked_completed es first).result.1
  have ru := (checked_completed eu second).result.1
  have address := after_address_outcome es eu same.inputs v6
  by_cases zero : port s = 0#64
  · have zeroU : port u = 0#64 := same.port.symm.trans zero
    rw [one_entry_update v6 sf zero] at rs
    rw [one_entry_update v6 uf zeroU] at ru
    rw [address] at rs
    exact rs.trans ru.symm
  · have nzU : port u ≠ 0#64 := fun h => zero (same.port.trans h)
    have udp := after_endpoint_outcome es eu same.inputs v6 sf uf same.port zero nzU
    rw [two_entry_update v6 sf zero] at rs
    rw [two_entry_update v6 uf nzU] at ru
    rw [address, udp] at rs
    exact rs.trans ru.symm

theorem same_public_status {s u t v : State} {left right : List Event}
    (es : Entry s) (eu : Entry u) (same : SamePublic s u)
    (first : Completed s t left) (second : Completed u v right) :
    t.readReg64 .x0 = v.readReg64 .x0 := by
  by_cases four : family s = 4#64
  · exact known_public_status es eu same false four (same.family.symm.trans four) first second
  · by_cases six : family s = 6#64
    · exact known_public_status es eu same true six (same.family.symm.trans six) first second
    · have otherFour : family u ≠ 4#64 := fun h => four (same.family.trans h)
      have otherSix : family u ≠ 6#64 := fun h => six (same.family.trans h)
      have a := (unknown_table_unchanged es four six first).1
      have b := (unknown_table_unchanged eu otherFour otherSix second).1
      exact a.trans b.symm

/-- A second entry with the same public inputs has a complete execution with
the same retirement trace and its own reference result. This relational
progress fact does not by itself model interleaved peer instructions. -/
theorem same_public_progress {s u t : State} {events : List Event}
    (es : Entry s) (eu : Entry u) (same : SamePublic s u)
    (first : Completed s t events) :
    ∃ v, Completed u v events ∧ Result u v := by
  obtain ⟨v, other, run⟩ := checked_run eu
  have trace := same_public_trace es eu same first run.completed
  exact ⟨v, trace.symm ▸ run.completed, run.result⟩

end Discv5.SetEndpoint.ARM64
