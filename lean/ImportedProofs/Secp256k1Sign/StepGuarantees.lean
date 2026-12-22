import Reference.Discv5StepCommit

namespace Discv5.Step

variable {i j : Input} {es : List Event}

/-- A caller can reserve room without first trusting the encoded event count. -/
def Sufficient (i : Input) : Prop :=
  65536 ≤ i.scratch ∧ room (i.count / 16) ≤ i.capacity

theorem short_iff (i : Input) :
    i.check.status = 1 ↔ i.scratch < 65536 ∨
      ∃ es, Checked i.events 0 i.count es ∧ i.capacity < room es.length := by
  unfold Input.check preflight
  by_cases h : i.scratch < 65536
  · simp [h,Verdict.status]
  rw [if_neg h,or_iff_right h]
  cases eq : scan i.events 0 i.count with
  | none =>
    constructor
    · simp [Verdict.status]
    · rintro ⟨es,valid,_⟩
      rw [valid.accept] at eq
      contradiction
  | some es =>
    change (if i.capacity < room es.length then Verdict.short else .ready es).status = 1 ↔ _
    constructor
    · split
      · exact fun _ => ⟨es,checked_of_scan eq,by assumption⟩
      · simp [Verdict.status]
    · rintro ⟨xs,valid,small⟩
      cases Option.some.inj (valid.accept.symm.trans eq)
      rw [if_pos small]
      rfl

theorem invalid_iff (i : Input) :
    i.check.status = 3 ↔ 65536 ≤ i.scratch ∧ scan i.events 0 i.count = none := by
  unfold Input.check preflight
  split
  · next small => simp [Verdict.status,Nat.not_le.mpr small]
  next enough =>
    cases scan i.events 0 i.count with
    | none => simp [Verdict.status,Nat.le_of_not_lt enough]
    | some es => by_cases small : i.capacity < room es.length <;> simp [small,Verdict.status]

theorem Sufficient.not_short (h : Sufficient i) : i.check.status ≠ 1 := by
  obtain ⟨size,capacity⟩ := h
  intro short
  rcases (short_iff i).mp short with small | ⟨es,valid,small⟩
  · omega
  · have bound := valid.extent.2.1
    unfold room at capacity small
    omega

theorem accepted_iff (i : Input) :
    i.check.status = 0 ↔ ∃ es, 65536 ≤ i.scratch ∧ Checked i.events 0 i.count es ∧
      room es.length ≤ i.capacity := by
  constructor
  · intro ok
    cases h : i.check with
    | ready es => exact ⟨es,(ready_iff _ _).mp h⟩
    | _ => simp [h,Verdict.status] at ok
  · rintro ⟨es,space,valid,bound⟩
    have good : i.check = .ready es := (ready_iff _ _).mpr ⟨space,valid,bound⟩
    rw [good]; rfl

/-- The event descriptors, wire bytes, node identity, timestamps and capacities are public.
    The generator key and tick entropy do not occur in this relation. -/
structure SameRequest (i j : Input) : Prop where
  node : i.node = j.node
  prior : i.prior = j.prior
  clock : i.tick.now = j.tick.now
  scratch : i.scratch = j.scratch
  events : i.events = j.events
  count : i.count = j.count
  capacity : i.capacity = j.capacity

theorem SameRequest.refl (i : Input) : SameRequest i i :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem SameRequest.check (h : SameRequest i j) : i.check = j.check := by
  rw [Input.check,Input.check,h.scratch,h.events,h.count,h.capacity]

theorem SameRequest.work (h : SameRequest i j) (es : List Event) :
    (start i es).work = (start j es).work ∧ (start i es).now = (start j es).now := by
  simp only [start,h.node,h.events,h.prior,h.clock,and_self]

end Discv5.Step
