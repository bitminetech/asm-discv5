import Proofs.Discv5SetEndpointX86_64Observe

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192

theorem event_touch_loan {g : Grants} {initial : Cpu} {event : Event} {a : Val}
    (granted : EventGranted g initial event) (touch : Touches event a) :
    ∃ region ∈ codeRegions initial ++ readRegions initial, region.Contains a := by
  rcases touch with ⟨k,fit,rfl⟩ | ⟨p,n,read,k,fit,rfl⟩ | ⟨p,n,write,k,fit,rfl⟩
  · obtain ⟨region,member,inside⟩ := granted.1
    exact ⟨region,List.mem_append_left _ member,(inside k fit).1⟩
  · obtain ⟨region,member,inside⟩ := granted.2.1 p n read
    exact ⟨region,List.mem_append_right _ member,(inside k fit).1⟩
  · obtain ⟨region,member,inside⟩ := granted.2.2 p n write
    have readable : region ∈ readRegions initial := by
      simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl <;> simp [readRegions]
    exact ⟨region,List.mem_append_right _ readable,(inside k fit).1⟩

theorem event_write_loan {g : Grants} {initial : Cpu} {event : Event} {a : Val}
    (granted : EventGranted g initial event) (write : Writes event a) :
    ∃ region ∈ writeRegions initial, region.Contains a := by
  obtain ⟨p,n,eq,k,fit,rfl⟩ := write
  obtain ⟨region,member,inside⟩ := granted.2.2 p n eq
  exact ⟨region,member,(inside k fit).1⟩

theorem writes_touch {event : Event} {a : Val} (write : Writes event a) : Touches event a :=
  Or.inr (Or.inr write)

theorem completed_contexts_disjoint {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (separate : Separate s u) (es : Entry g s) (eu : Entry h u)
    (first : Completed g s t left) (second : Completed h u v right) :
    ∀ e ∈ left, ∀ f ∈ right, ∀ a, ¬(Writes e a ∧ Touches f a) ∧ ¬(Writes f a ∧ Touches e a) := by
  intro e em f fm a
  have eg := completed_granted es first e em
  have fg := completed_granted eu second f fm
  constructor
  · intro both
    obtain ⟨r,rm,ra⟩ := event_write_loan eg both.1
    obtain ⟨q,qm,qa⟩ := event_touch_loan fg both.2
    exact separate.1 r rm q qm a ⟨ra,qa⟩
  · intro both
    obtain ⟨r,rm,ra⟩ := event_touch_loan eg both.2
    obtain ⟨q,qm,qa⟩ := event_write_loan fg both.1
    exact separate.2 r rm q qm a ⟨ra,qa⟩

end Discv5.SetEndpoint.X86_64
