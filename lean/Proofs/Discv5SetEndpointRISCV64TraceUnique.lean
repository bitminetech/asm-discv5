import Proofs.Discv5SetEndpointRISCV64ChildBounds
import Proofs.Discv5SetEndpointRISCV64Footprint

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem NativeRetires.same_length {s t u : Machine} {n : Nat}
    (first : NativeRetires s n t) (second : NativeRetires s n u) : t = u := by
  obtain ⟨k,rest,count⟩ := first.prefix second (Nat.le_refl _)
  have zero : k = 0 := by omega
  subst k
  cases rest with | done => rfl

theorem store_trace_unique {p : Placement} {base : Address} {s t u : Machine}
    {left right : List Discv5.StoreBE.RISCV64.Access}
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) base s)
    (first : Discv5.StoreBE.RISCV64.Call base s t left)
    (second : Discv5.StoreBE.RISCV64.Call base s u right) : left = right ∧ t = u := by
  have samePublic : Discv5.StoreBE.RISCV64.SamePublic s s := ⟨rfl,rfl,rfl,rfl⟩
  have traces := (_root_.RISCV64.discv5_store_be.equal.publicTrace (storePlacement p)
    base s s t u left right ready ready samePublic first second).1
  have a := store_native first.retires
  have b := store_native second.retires
  rw [← traces] at b
  exact ⟨traces,a.same_length b⟩

theorem entry_trace_unique {p : Placement} {base : Address} {s t u : Machine}
    {left right : List Discv5.EntrySet.RISCV64.Access}
    (ready : Discv5.EntrySet.RISCV64.Entry p s base)
    (first : Discv5.EntrySet.RISCV64.Completed base s t left)
    (second : Discv5.EntrySet.RISCV64.Completed base s u right) : left = right ∧ t = u := by
  obtain ⟨expected,trace,completed,bound,native,extension,progress,unique⟩ :=
    _root_.RISCV64.discv5_entry_set.equal.termination p s base ready
  have a := unique t left first
  have b := unique u right second
  exact ⟨a.2.trans b.2.symm,a.1.trans b.1.symm⟩

private theorem site_same (base : Address) (i j : SiteIndex)
    (same : sitePC base i = sitePC base j) : i = j := by
  have offsets := (BitVec.add_right_inj base).mp same
  have distinct : ∀ i j : SiteIndex, BitVec.ofNat 64 (siteAt i).offset =
      BitVec.ofNat 64 (siteAt j).offset → i = j := by decide +kernel
  exact distinct i j offsets

private theorem site_entry_apart (base : Address) (i : SiteIndex) : sitePC base i ≠ entrySetPC base := by
  intro same
  have eq := (BitVec.add_right_inj base).mp (by simpa [sitePC,entrySetPC,BitVec.sub_eq_add_neg] using same)
  have impossible : ∀ i : SiteIndex, BitVec.ofNat 64 (siteAt i).offset ≠ (-544#64) := by decide +kernel
  exact impossible i eq

private theorem site_store_apart (base : Address) (i : SiteIndex) : sitePC base i ≠ storeBEPC base := by
  intro same
  have eq := (BitVec.add_right_inj base).mp (by simpa [sitePC,storeBEPC,BitVec.sub_eq_add_neg] using same)
  have impossible : ∀ i : SiteIndex, BitVec.ofNat 64 (siteAt i).offset ≠ (-4816#64) := by decide +kernel
  exact impossible i eq

private theorem entry_store_apart (base : Address) : entrySetPC base ≠ storeBEPC base := by
  intro same
  simp [entrySetPC,storeBEPC,BitVec.sub_eq_add_neg] at same

/-- The actual wrapper and linked helper retirements determine their full
observation trace and returned machine state. -/
theorem replay_trace_unique {p : Placement} {s t u : Machine} {base stop : Address}
    {left right : List Event}
    (first : Replay p base stop s left t) (returned : t.regs.get? .PC = some stop)
    (second : Replay p base stop s right u) (otherReturned : u.regs.get? .PC = some stop) :
    left = right ∧ t = u := by
  induction first generalizing right u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | entrySet _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | storeBE pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next i pc inside _ _ step _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | entrySet _ _ childPC => exact False.elim (site_entry_apart base i (Option.some.inj (pc.symm.trans childPC)))
    | storeBE childPC => exact False.elim (site_store_apart base i (Option.some.inj (pc.symm.trans childPC)))
    | next j otherPC _ _ _ otherStep tail =>
      have same := site_same base i j (Option.some.inj (pc.symm.trans otherPC))
      subst j
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨trace,final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ :: ·) trace,final⟩
  | entrySet offset call pc inside callerLink ready executed resumed _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | next i sitePC => exact False.elim (site_entry_apart base i (Option.some.inj (sitePC.symm.trans pc)))
    | storeBE childPC => exact False.elim (entry_store_apart base (Option.some.inj (pc.symm.trans childPC)))
    | entrySet otherOffset otherCall otherPC _ otherLink otherReady otherRun otherResumed tail =>
      obtain ⟨trace,same⟩ := entry_trace_unique ready executed otherRun
      cases same
      cases trace
      obtain ⟨trace,final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ ++ ·) trace,final⟩
  | storeBE pc inside callerLink ready executed resumed _ ih =>
    cases second with
    | done => exact False.elim (inside (Option.some.inj (pc.symm.trans otherReturned)))
    | next i sitePC => exact False.elim (site_store_apart base i (Option.some.inj (sitePC.symm.trans pc)))
    | entrySet _ _ childPC => exact False.elim (entry_store_apart base (Option.some.inj (childPC.symm.trans pc)))
    | storeBE otherPC _ otherLink otherReady otherRun otherResumed tail =>
      obtain ⟨trace,same⟩ := store_trace_unique ready executed otherRun
      cases same
      cases trace
      obtain ⟨trace,final⟩ := ih returned tail otherReturned
      exact ⟨congrArg (_ ++ ·) trace,final⟩

theorem completed_trace_unique {p : Placement} {s t u : Machine} {base : Address}
    {left right : List Event} (first : Completed p base s t left)
    (second : Completed p base s u right) : left = right ∧ t = u :=
  replay_trace_unique first.1 first.2 second.1 second.2

/-- A partial wrapper replay agrees with the corresponding prefix of any
completed replay, including whole linked helper calls. -/
theorem replay_trace_prefix {p : Placement} {s t u : Machine} {base stop : Address}
    {left right : List Event}
    (first : Replay p base stop s left t) (returned : t.regs.get? .PC = some stop)
    (second : Replay p base stop s right u) :
    ∃ suffix, left = right ++ suffix ∧ Replay p base stop u suffix t := by
  induction first generalizing right u with
  | done =>
    cases second with
    | done => exact ⟨[],rfl,.done _⟩
    | next _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | entrySet _ _ pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
    | storeBE pc inside => exact False.elim (inside (Option.some.inj (pc.symm.trans returned)))
  | next i pc inside fetched decoded step rest ih =>
    cases second with
    | done => exact ⟨_,by simp,.next i pc inside fetched decoded step rest⟩
    | entrySet _ _ childPC => exact False.elim (site_entry_apart base i (Option.some.inj (pc.symm.trans childPC)))
    | storeBE childPC => exact False.elim (site_store_apart base i (Option.some.inj (pc.symm.trans childPC)))
    | next j otherPC _ _ _ otherStep tail =>
      have same := site_same base i j (Option.some.inj (pc.symm.trans otherPC))
      subst j
      have state := EStateM.Result.ok.inj (step.symm.trans otherStep)
      cases state.2
      obtain ⟨suffix,trace,remaining⟩ := ih returned tail
      exact ⟨suffix,congrArg (_ :: ·) trace,remaining⟩
  | entrySet offset call pc inside callerLink ready executed resumed rest ih =>
    cases second with
    | done => exact ⟨_,by simp,.entrySet offset call pc inside callerLink ready executed resumed rest⟩
    | next i sitePC => exact False.elim (site_entry_apart base i (Option.some.inj (sitePC.symm.trans pc)))
    | storeBE childPC => exact False.elim (entry_store_apart base (Option.some.inj (pc.symm.trans childPC)))
    | entrySet otherOffset otherCall otherPC _ otherLink otherReady otherRun otherResumed tail =>
      obtain ⟨trace,same⟩ := entry_trace_unique ready executed otherRun
      cases same
      cases trace
      obtain ⟨suffix,eq,remaining⟩ := ih returned tail
      exact ⟨suffix,by simp only [List.append_assoc,eq],remaining⟩
  | storeBE pc inside callerLink ready executed resumed rest ih =>
    cases second with
    | done => exact ⟨_,by simp,.storeBE pc inside callerLink ready executed resumed rest⟩
    | next i sitePC => exact False.elim (site_store_apart base i (Option.some.inj (sitePC.symm.trans pc)))
    | entrySet _ _ childPC => exact False.elim (entry_store_apart base (Option.some.inj (childPC.symm.trans pc)))
    | storeBE otherPC _ otherLink otherReady otherRun otherResumed tail =>
      obtain ⟨trace,same⟩ := store_trace_unique ready executed otherRun
      cases same
      cases trace
      obtain ⟨suffix,eq,remaining⟩ := ih returned tail
      exact ⟨suffix,by simp only [List.append_assoc,eq],remaining⟩

/-- Any property established for one complete replay transfers to every
complete replay from that exact starting machine. -/
theorem completed_property_transfer {p : Placement} {s : Machine} {base : Address}
    (property : List Event → Machine → Prop)
    (witness : ∃ trace t, Completed p base s t trace ∧ property trace t) :
    ∀ trace t, Completed p base s t trace → property trace t := by
  obtain ⟨expected,finish,done,holds⟩ := witness
  intro trace t actual
  obtain ⟨sameTrace,sameState⟩ := completed_trace_unique done actual
  cases sameTrace
  cases sameState
  exact holds

theorem replay_prefix_granted {p : Placement} {s t u : Machine} {base : Address}
    {whole partTrace : List Event}
    (full : Completed p base s t whole)
    (grants : ∀ e ∈ whole, EventGranted p s base e)
    (prefixRun : Replay p base (link s) s partTrace u) :
    (∀ e ∈ partTrace, EventGranted p s base e) ∧ partTrace.length ≤ whole.length := by
  obtain ⟨suffix,eq,remaining⟩ := replay_trace_prefix full.1 full.2 prefixRun
  constructor
  · intro e member
    apply grants e
    rw [eq]
    exact List.mem_append_left suffix member
  · rw [eq,List.length_append]; omega

theorem replay_prefix_no_peer_conflict {p : Placement} {s t u : Machine} {base peer : Address}
    {whole partTrace : List Event} (full : Completed p base s t whole)
    (grants : ∀ e ∈ whole, EventGranted p s base e)
    (prefixRun : Replay p base (link s) s partTrace u)
    (away : ∀ a, Protected s base a → p.physical a ≠ peer) :
    ∀ e ∈ partTrace, ∀ a, EventFootprint e a → p.physical a ≠ peer :=
  granted_trace_no_conflict (replay_prefix_granted full grants prefixRun).1 away

end Discv5.SetEndpoint.RISCV64
