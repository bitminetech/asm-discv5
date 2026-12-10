import Proofs.Discv5SetEndpointARM64Grants

namespace Discv5.SetEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

theorem access_touch_loan {s : State} {code : Region} {e : Access} {a : Address}
    (codeMember : code ∈ textRegions s) (grant : permitted s code e.pc e.read e.write)
    (touch : AccessTouches e a) : ∃ r ∈ loans s, r.Contains a := by
  rcases touch with ⟨i, hi, rfl⟩ | ⟨p,w,i,read,hi,rfl⟩ | ⟨p,w,i,write,hi,rfl⟩
  · exact ⟨code, by simp [loans, codeMember], grant.1 i hi⟩
  · obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.1 p w read
    exact ⟨r, by simp [loans, member], span i hi⟩
  · obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.2 p w write
    have readMember : r ∈ readRegions s := by
      simp only [writeRegions, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl <;> simp [readRegions]
    exact ⟨r, by simp [loans, readMember], span i hi⟩

theorem access_write_loan {s : State} {code : Region} {e : Access} {a : Address}
    (grant : permitted s code e.pc e.read e.write) (write : AccessWrites e a) :
    ∃ r ∈ writeRegions s, r.Contains a := by
  obtain ⟨p,w,i,eq,hi,rfl⟩ := write
  obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.2 p w eq
  exact ⟨r, member, span i hi⟩

theorem event_touch_loan {s : State} {e : Event} {a : Address}
    (direct : directGranted s e) (nested : nestedGranted s e) (touch : Touches e a) :
    ∃ r ∈ loans s, r.Contains a := by
  cases e with
  | caller obs => exact access_touch_loan (by simp [textRegions]) direct touch
  | entrySet child =>
    cases child with
    | caller obs => exact access_touch_loan (by simp [textRegions]) nested touch
    | copy obs => exact access_touch_loan (e := ⟨obs.pc,obs.read,obs.write⟩) (by simp [textRegions]) nested touch
  | storeBE obs =>
    rcases touch with ⟨i, hi, rfl⟩ | write
    · exact ⟨storeCode s, by simp [loans, textRegions], nested.1 i hi⟩
    · exact ⟨stack s, by simp [loans, readRegions], (nested.2.2.2.2 a write).1⟩

theorem event_write_loan {s : State} {e : Event} {a : Address}
    (direct : directGranted s e) (nested : nestedGranted s e) (write : Writes e a) :
    ∃ r ∈ writeRegions s, r.Contains a := by
  cases e with
  | caller obs => exact access_write_loan direct write
  | entrySet child =>
    cases child with
    | caller obs => exact access_write_loan nested write
    | copy obs => exact access_write_loan (e := ⟨obs.pc,obs.read,obs.write⟩) nested write
  | storeBE obs => exact ⟨stack s, by simp [writeRegions], (nested.2.2.2.2 a write).1⟩

/-- Actual caller, table-child, copy-child and store retirements from two
completed calls cannot conflict under exclusive write loans. -/
theorem disjoint_retirements {s u t v : State} {left right : List Event}
    (separate : Separate s u) (es : Entry s) (eu : Entry u)
    (first : Completed s t left) (second : Completed u v right) :
    ∀ e ∈ left, ∀ f ∈ right, ∀ a, ¬ (Writes e a ∧ Touches f a) ∧ ¬ (Writes f a ∧ Touches e a) := by
  have gs := all_retirements_granted es first
  have gu := all_retirements_granted eu second
  intro e he f hf a
  constructor
  · rintro ⟨write, touch⟩
    obtain ⟨r, rm, ra⟩ := event_write_loan (gs.1 e he) (gs.2 e he) write
    obtain ⟨q, qm, qa⟩ := event_touch_loan (gu.1 f hf) (gu.2 f hf) touch
    exact separate.1 r rm q qm a ra qa
  · rintro ⟨write, touch⟩
    obtain ⟨r, rm, ra⟩ := event_write_loan (gu.1 f hf) (gu.2 f hf) write
    obtain ⟨q, qm, qa⟩ := event_touch_loan (gs.1 e he) (gs.2 e he) touch
    exact separate.2 r rm q qm a ra qa

end Discv5.SetEndpoint.ARM64
