import Proofs.Discv5SetEndpointARM64FirstRaw

namespace Discv5.SetEndpoint.ARM64

open Arm64

/-- The native first child receives the same public table-update inputs even
when endpoint and existing table values differ. -/
theorem ip_child_public {s u : State} (es : Entry s) (eu : Entry u)
    (same : IPPublic s u) (v6 : Bool) :
    Discv5.EntrySet.ARM64.SamePublic (ipLinked s v6) (ipLinked u v6) := by
  have ps := ip_registers s v6
  have pu := ip_registers u v6
  have oldS := (stack_old_entries es (u:=ipLinked s v6) (spilled_frame es 6 (by decide)) ps.1).2
  have oldU := (stack_old_entries eu (u:=ipLinked u v6) (spilled_frame eu 6 (by decide)) pu.1).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change entrySetPC s.pc = entrySetPC u.pc
    rw [same.pc]
  · change localSP s = localSP u
    simp [localSP, same.sp]
  · change sitePC s.pc (ipSite v6)+4#64 = sitePC u.pc (ipSite v6)+4#64
    rw [same.pc]
  · simp [Discv5.EntrySet.ARM64.stateAddress, ps.1, pu.1, same.statePointer]
  · rw [ps.2.1, pu.2.1]
    simp [ipKey, literalRegion, same.pc]
  · rw [ps.2.2, pu.2.2]
    simp [ipValue, endpointRegion, same.endpointPointer]
  · rw [address_row es v6, address_row eu v6]
    cases v6 <;> rfl
  · rw [oldS, oldU]
    exact same.keys

theorem ip_child_trace {s u t v : State} {left right : List Discv5.EntrySet.ARM64.Event}
    (es : Entry s) (eu : Entry u) (same : IPPublic s u) (v6 : Bool)
    (first : Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t left)
    (second : Discv5.EntrySet.ARM64.Completed (ipLinked u v6) v right) : left = right :=
  _root_.ARM64.discv5_entry_set.equal.publicTrace _ _ _ _ _ _
    (ip_entry es v6) (ip_entry eu v6) (ip_child_public es eu same v6) first second

/-- Every native retirement in the linked address table call is granted by
the verified callee's concrete entry contract. -/
theorem ip_child_grants {s t : State} {events : List Discv5.EntrySet.ARM64.Event}
    (entry : Entry s) (v6 : Bool)
    (done : Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t events) :
    ∀ event ∈ events, Discv5.EntrySet.ARM64.Granted (ipLinked s v6) event :=
  (_root_.ARM64.discv5_entry_set.equal.memorySafety _ _ _ (ip_entry entry v6) done).1

/-- Equal old keys and equal update decisions produce equal new keys,
independently of the corresponding values. -/
theorem update_keys_agree (a b : List Discv5.EntrySet.Entry) (x y : Discv5.EntrySet.Entry)
    (keys : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key)
    (key : x.key = y.key)
    (decision : Discv5.EntrySet.decideUpdate a x.key = Discv5.EntrySet.decideUpdate b y.key) :
    (Discv5.EntrySet.update a x).2.map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.update b y).2.map Discv5.EntrySet.Entry.key := by
  unfold Discv5.EntrySet.update
  rw [decision]
  cases Discv5.EntrySet.decideUpdate b y.key <;>
    simp [List.map_set, List.map_take, List.map_drop, keys, key]

theorem after_address_keys {s u : State} (es : Entry s) (eu : Entry u)
    (same : IPPublic s u) (v6 : Bool) :
    (afterAddress s v6).2.map Discv5.EntrySet.Entry.key =
      (afterAddress u v6).2.map Discv5.EntrySet.Entry.key := by
  have pub :=  ip_child_public es eu same v6
  have decision := (Discv5.EntrySet.ARM64.same_public_outcome pub).2.2
  have keys := pub.2.2.2.2.2.2.2
  have key := pub.2.2.2.2.2.2.1
  have output := update_keys_agree _ _ _ _ keys key decision
  have ps := (ip_registers s v6).1
  have pu := (ip_registers u v6).1
  have oldS := (stack_old_entries es (u:=ipLinked s v6) (spilled_frame es 6 (by decide)) ps).2
  have oldU := (stack_old_entries eu (u:=ipLinked u v6) (spilled_frame eu 6 (by decide)) pu).2
  rw [oldS, oldU, address_row es v6, address_row eu v6] at output
  exact output

theorem after_address_outcome {s u : State} (es : Entry s) (eu : Entry u)
    (same : IPPublic s u) (v6 : Bool) :
    (afterAddress s v6).1 = (afterAddress u v6).1 := by
  have decision := (Discv5.EntrySet.ARM64.same_public_outcome (ip_child_public es eu same v6)).2.2
  have oldS := (stack_old_entries es (u:=ipLinked s v6) (spilled_frame es 6 (by decide)) (ip_registers s v6).1).2
  have oldU := (stack_old_entries eu (u:=ipLinked u v6) (spilled_frame eu 6 (by decide)) (ip_registers u v6).1).2
  rw [oldS, oldU, address_row es v6, address_row eu v6] at decision
  unfold afterAddress Discv5.EntrySet.update
  rw [decision]
  cases Discv5.EntrySet.decideUpdate (Discv5.EntrySet.ARM64.oldEntries u) (addressRow u v6).key <;> rfl

end Discv5.SetEndpoint.ARM64
