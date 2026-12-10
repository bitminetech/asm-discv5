import Proofs.Discv5SetEndpointARM64Public

namespace Discv5.SetEndpoint.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 2100000
open Discv5.Bucket.ARM64 (offset_in)

/-- Every decoded instruction site is inside the caller image and executable
under the original endpoint entry grants. -/
theorem caller_fetch_granted {s : State} (entry : Entry s) (i : Site) :
    Discv5.EntrySet.ARM64.Span (callerCode s) (sitePC s.pc i) 4 ∧
      s.mem.canExec (sitePC s.pc i) 4 = true := by
  refine ⟨?_, (entry.callerImage i).2.1⟩
  intro k fit
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (entry.codeValid (callerCode s) (by simp [textRegions]))
    (by change 4*i.val+k<236; have bound := i.isLt; omega)

/-- Any slice of a declared input region retains the caller's read grant. -/
theorem read_slice_granted {s : State} (entry : Entry s) (r : Region)
    (member : r ∈ readRegions s) (off width : Nat) (fit : off + width ≤ r.size) :
    Discv5.EntrySet.ARM64.Span r (r.base + BitVec.ofNat 64 off) width ∧
      s.mem.canRead (r.base + BitVec.ofNat 64 off) width = true := by
  refine ⟨?_, ?_⟩
  · intro k bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.readValid r member) (by omega)
  · exact Discv5.EntrySet.ARM64.read_piece s.mem r fit (entry.readGrant r member)

/-- Any slice of a declared output region retains the caller's write grant. -/
theorem write_slice_granted {s : State} (entry : Entry s) (r : Region)
    (valid : r.Valid) (member : r ∈ writeRegions s) (off width : Nat) (fit : off + width ≤ r.size) :
    Discv5.EntrySet.ARM64.Span r (r.base + BitVec.ofNat 64 off) width ∧
      s.mem.canWrite (r.base + BitVec.ofNat 64 off) width = true := by
  refine ⟨?_, ?_⟩
  · intro k bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in valid (by omega)
  · exact Discv5.EntrySet.ARM64.write_piece s.mem r fit (entry.writeGrant r member)

theorem caller_read_granted {s : State} (entry : Entry s) (i : Site) (r : Region)
    (member : r ∈ readRegions s) (off width : Nat) (fit : off + width ≤ r.size) :
    permitted s (callerCode s) (sitePC s.pc i)
      (some (r.base + BitVec.ofNat 64 off, width)) none := by
  obtain ⟨span, grant⟩ := read_slice_granted entry r member off width fit
  refine ⟨(caller_fetch_granted entry i).1, (caller_fetch_granted entry i).2, ?_, ?_⟩
  · intro a w equal
    cases equal
    exact ⟨⟨r, member, span⟩, grant⟩
  · intro a w equal
    cases equal

theorem caller_write_granted {s : State} (entry : Entry s) (i : Site) (r : Region)
    (valid : r.Valid) (member : r ∈ writeRegions s) (off width : Nat) (fit : off + width ≤ r.size) :
    permitted s (callerCode s) (sitePC s.pc i)
      none (some (r.base + BitVec.ofNat 64 off, width)) := by
  obtain ⟨span, grant⟩ := write_slice_granted entry r valid member off width fit
  refine ⟨(caller_fetch_granted entry i).1, (caller_fetch_granted entry i).2, ?_, ?_⟩
  · intro a w equal
    cases equal
  · intro a w equal
    cases equal
    exact ⟨⟨r, member, span⟩, grant⟩

theorem caller_register_granted {s : State} (entry : Entry s) (i : Site) :
    permitted s (callerCode s) (sitePC s.pc i) none none := by
  refine ⟨(caller_fetch_granted entry i).1, (caller_fetch_granted entry i).2, ?_, ?_⟩
  · intro a w equal
    cases equal
  · intro a w equal
    cases equal

theorem caller_stack_write {s : State} (entry : Entry s) (i : Site) (k : Nat) (fit : k < 6) :
    permitted s (callerCode s) (sitePC s.pc i) none
      (some (localSP s + BitVec.ofNat 64 (16*k), 16)) := by
  have grant := caller_write_granted entry i (stack s) (stack_valid entry)
    (by simp [writeRegions]) (96+16*k) 16 (by change 96+16*k+16≤208; omega)
  rw [local_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant

theorem caller_stack_read {s : State} (entry : Entry s) (i : Site) (k : Nat) (fit : k < 6) :
    permitted s (callerCode s) (sitePC s.pc i)
      (some (localSP s + BitVec.ofNat 64 (16*k), 16)) none := by
  have grant := caller_read_granted entry i (stack s) (by simp [readRegions])
    (96+16*k) 16 (by change 96+16*k+16≤208; omega)
  rw [local_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant

theorem caller_endpoint_read {s : State} (entry : Entry s) (i : Site) (off : Nat)
    (fit : off + 8 ≤ 32) :
    permitted s (callerCode s) (sitePC s.pc i)
      (some ((endpointRegion s).base + BitVec.ofNat 64 off, 8)) none :=
  caller_read_granted entry i (endpointRegion s) (by simp [readRegions]) off 8 fit

@[simp] theorem all_direct_append (s : State) (left right : List Event) :
    AllDirect s (left ++ right) ↔ AllDirect s left ∧ AllDirect s right := by
  constructor
  · intro all
    exact ⟨fun e h => all e (List.mem_append_left right h),
      fun e h => all e (List.mem_append_right left h)⟩
  · rintro ⟨a, b⟩ e member
    rcases List.mem_append.mp member with h | h
    · exact a e h
    · exact b e h

@[simp] theorem all_direct_cons (s : State) (e : Event) (tail : List Event) :
    AllDirect s (e :: tail) ↔ directGranted s e ∧ AllDirect s tail := by
  simp [AllDirect]

@[simp] theorem all_direct_nil (s : State) : AllDirect s [] := by simp [AllDirect]

@[simp] theorem all_entry_direct (s : State) (events : List Discv5.EntrySet.ARM64.Event) :
    AllDirect s (events.map Event.entrySet) := by simp [AllDirect, directGranted]

@[simp] theorem all_store_direct (s : State) (events : List Discv5.StoreBE.ARM64.Observation) :
    AllDirect s (events.map Event.storeBE) := by simp [AllDirect, directGranted]

theorem marked_granted {s : State} (entry : Entry s) (i : Site) : directGranted s (marked s i) :=
  caller_register_granted entry i

theorem marked_list_granted {s : State} (entry : Entry s) (sites : List Site) :
    ∀ e ∈ sites.map (marked s), directGranted s e := by
  intro e member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact marked_granted entry i

theorem save_events_granted {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    ∀ e ∈ saveEvents s n, directGranted s e := by
  induction n with
  | zero => simp [saveEvents]
  | succ n ih =>
    intro e member
    simp only [saveEvents, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with prior | rfl
    · exact ih (by omega) e prior
    · let i : Site := ⟨n+2, by omega⟩
      have grant := caller_stack_write entry i (n+1) (by omega)
      simpa [directGranted, sitePC, i] using grant

theorem setup_events_granted {s : State} (entry : Entry s) :
    ∀ e ∈ setupEvents s, directGranted s e := by
  intro e member
  simp only [setupEvents, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with (rfl | rfl) | saved
  · have grant := caller_stack_write entry 0 0 (by decide)
    simpa [directGranted, sitePC] using grant
  · exact marked_granted entry 1
  · exact save_events_granted entry 5 (by decide) e saved

theorem restore_events_granted {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    ∀ e ∈ restoreTrace s n, directGranted s e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e member
    simp only [restoreTrace, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with prior | rfl
    · exact ih (by omega) e prior
    · have grant := caller_stack_read entry (restoreSite n) (5-n) (by omega)
      have arithmetic : 8 * (2 * (5-n)) = 16 * (5-n) := by omega
      simpa [directGranted, restoreAccess, Discv5.Bucket.ARM64.slot, arithmetic] using grant

theorem finish_events_granted {s : State} (entry : Entry s) :
    ∀ e ∈ finishTrace s, directGranted s e := by
  intro e member
  simp only [finishTrace, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with prior | rfl | rfl
  · exact restore_events_granted entry 5 (by decide) e prior
  · have grant := caller_stack_read entry 57 0 (by decide)
    simpa [directGranted] using grant
  · exact marked_granted entry 58

theorem dispatch_events_granted {s : State} (entry : Entry s) :
    ∀ e ∈ dispatchEvents s, directGranted s e := by
  intro e member
  simp only [dispatchEvents, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with (rfl | rfl | rfl) | extra
  · have grant := caller_endpoint_read entry 10 8 (by decide)
    exact grant
  · exact marked_granted entry 11
  · exact marked_granted entry 12
  · by_cases four : family s = 4#64
    · simp [four] at extra
    · simp only [four, if_false, List.mem_cons, List.mem_nil_iff, or_false] at extra
      rcases extra with rfl | rfl
      · exact marked_granted entry 23
      · exact marked_granted entry 24

theorem ip_prefix_granted {s : State} (entry : Entry s) (v6 : Bool) :
    ∀ e ∈ ipPrefixEvents s v6, directGranted s e := by
  intro e member
  simp only [ipPrefixEvents, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with mapped | rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp mapped
    exact marked_granted entry (ipInstruction v6 i)
  · exact marked_granted entry (ipSite v6)

theorem port_setup_granted {s : State} (entry : Entry s) (v6 : Bool) :
    ∀ e ∈ portSetupEvents s v6, directGranted s e :=
  marked_list_granted entry _

theorem port_decision_granted {s : State} (entry : Entry s) :
    ∀ e ∈ portDecisionEvents s, directGranted s e := by
  intro e member
  simp only [portDecisionEvents, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl
  · have grant := caller_endpoint_read entry 34 0 (by decide)
    simpa [directGranted] using grant
  · exact marked_granted entry 35

/-- The caller's direct retirements on the unknown-family path obey the
original entry grants; the child-free path leaves the table unchanged. -/
theorem unknown_direct_granted {s t : State} {events : List Event} (entry : Entry s)
    (four : family s ≠ 4#64) (six : family s ≠ 6#64) (done : Completed s t events) :
    AllDirect s events := by
  obtain ⟨u, complete, _, _, _, _⟩ := unknown_family entry four six
  have trace := (completed_unique entry done complete).2
  rw [trace]
  simp only [unknownTrace, all_direct_append, all_direct_cons, all_direct_nil, and_true]
  exact ⟨⟨⟨⟨setup_events_granted entry, marked_granted entry 7, marked_granted entry 8,
    marked_granted entry 9⟩, dispatch_events_granted entry⟩, marked_granted entry 51⟩,
    finish_events_granted entry⟩

theorem zero_direct_granted {s t : State} {events : List Event} (entry : Entry s)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (zero : port s = 0#64) (done : Completed s t events) : AllDirect s events := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨_, _, first, ip, _, _⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨last, tail, pc, live, _, _, _, _⟩ := zero_port_finish entry v6 known zero ip
  have path := (prologue entry).append (config.append (dispatched.append (first.append tail)))
  have complete : Completed s last _ := ⟨path, pc, live⟩
  rw [(completed_unique entry done complete).2]
  simp only [all_direct_append, all_direct_cons, all_direct_nil, all_entry_direct, and_true]
  repeat' first
    | exact setup_events_granted entry
    | exact dispatch_events_granted entry
    | exact ip_prefix_granted entry v6
    | exact port_setup_granted entry v6
    | exact port_decision_granted entry
    | exact finish_events_granted entry
    | exact marked_granted entry _
    | apply And.intro

theorem positive_direct_granted {s t : State} {events : List Event} (entry : Entry s)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (nonzero : port s ≠ 0#64) (done : Completed s t events) : AllDirect s events := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨_, _, first, ip, _, _⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨_, _, be, stored, _, _⟩ := store_port entry _root_.ARM64.discv5_store_be.equal v6 ip nonzero
  obtain ⟨_, _, udp, changed, _, _⟩ := udp_call entry _root_.ARM64.discv5_entry_set.equal ip stored nonzero
  obtain ⟨last, tail, pc, live, _, _, _, _⟩ := positive_finish entry known nonzero changed
  have path := (prologue entry).append (config.append (dispatched.append (first.append (be.append (udp.append tail)))))
  have complete : Completed s last _ := ⟨path, pc, live⟩
  rw [(completed_unique entry done complete).2]
  simp only [all_direct_append, all_direct_cons, all_direct_nil, all_entry_direct, all_store_direct, and_true]
  repeat' first
    | exact setup_events_granted entry
    | exact dispatch_events_granted entry
    | exact ip_prefix_granted entry v6
    | exact port_setup_granted entry v6
    | exact port_decision_granted entry
    | exact finish_events_granted entry
    | exact marked_granted entry _
    | exact marked_list_granted entry _
    | apply And.intro

/-- Every direct caller retirement in every completed path has the original
endpoint entry's fetch and data grants. Child events are handled separately. -/
theorem direct_granted {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) : AllDirect s events := by
  by_cases four : family s = 4#64
  · by_cases zero : port s = 0#64
    · exact zero_direct_granted entry false four zero done
    · exact positive_direct_granted entry false four zero done
  · by_cases six : family s = 6#64
    · by_cases zero : port s = 0#64
      · exact zero_direct_granted entry true six zero done
      · exact positive_direct_granted entry true six zero done
    · exact unknown_direct_granted entry four six done

/-- The exact linked store_be trace fetches from its original image and writes
only granted bytes of the endpoint's private stack. -/
theorem store_trace_granted {s : State} (entry : Entry s)
    (event : Discv5.StoreBE.ARM64.Observation)
    (member : event ∈ Discv5.StoreBE.ARM64.publicTrace (storeBEPC s.pc)
      (portBuffer s).base (portBuffer s).size) : storeGranted s event := by
  obtain ⟨i, fit, fetch⟩ := Discv5.StoreBE.ARM64.trace_fetches member
  have executable : s.mem.canExec event.fetch 4 = true := by
    rw [fetch]
    exact (entry.storeImage ⟨i, fit⟩).2.1
  refine ⟨?_, executable, Discv5.StoreBE.ARM64.trace_leaf _ _ _ _ member,
    Discv5.StoreBE.ARM64.trace_granted _ _ _ _ member, ?_⟩
  · intro k width
    rw [fetch, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.codeValid (storeCode s) (by simp [textRegions]))
      (by change 4*i+k<28; omega)
  · intro a written
    have occurs : a ∈ (Discv5.StoreBE.ARM64.publicTrace (storeBEPC s.pc)
        (portBuffer s).base (portBuffer s).size).filterMap Discv5.StoreBE.ARM64.Observation.write :=
      List.mem_filterMap.mpr ⟨event, member, written⟩
    rw [Discv5.StoreBE.ARM64.trace_writes] at occurs
    obtain ⟨j, within, address⟩ := List.mem_map.mp occurs
    have jfit : j < (portBuffer s).size := List.mem_range.mp within
    have bound := (port_width_bounds (port s).toNat).2
    have off : (portBuffer s).base + BitVec.ofNat 64 j =
        (stack s).base + BitVec.ofNat 64 (192+j) := by
      rw [port_buffer_eq]
      change ((stack s).base + BitVec.ofNat 64 192) + BitVec.ofNat 64 j = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have grant := write_slice_granted entry (stack s) (stack_valid entry)
      (by simp [writeRegions]) (192+j) 1 (by change 192+j+1≤208; change j<portWidth (port s).toNat at jfit; omega)
    rw [← address, off]
    exact ⟨by simpa using grant.1 0 (by decide), grant.2⟩

/-- Fetches in either native table child refer to the original linked images. -/
def childFetchGranted (s : State) : Discv5.EntrySet.ARM64.Event → Prop
  | .caller o => Discv5.EntrySet.ARM64.Span (entryCode s) o.pc 4 ∧ s.mem.canExec o.pc 4 = true
  | .copy o => Discv5.EntrySet.ARM64.Span (copyCode s) o.pc 4 ∧ s.mem.canExec o.pc 4 = true

theorem child_fetch_translated {s u : State} (frame : Frame s u.mem)
    (pc : u.pc = entrySetPC s.pc) {event : Discv5.EntrySet.ARM64.Event}
    (grant : Discv5.EntrySet.ARM64.Granted u event) : childFetchGranted s event := by
  have codeEq : Discv5.EntrySet.ARM64.code u = entryCode s := by
    simp [Discv5.EntrySet.ARM64.code, entryCode, pc]
  have copyEq : Discv5.EntrySet.ARM64.copyCode u = copyCode s := by
    simp [Discv5.EntrySet.ARM64.copyCode, copyCode, pc]
  cases event with
  | caller o =>
    change Discv5.EntrySet.ARM64.permitted u _ _ _ _ at grant
    change Discv5.EntrySet.ARM64.Span (entryCode s) o.pc 4 ∧ _
    rw [← codeEq]
    exact ⟨grant.1, by rw [← frame.executable]; exact grant.2.1⟩
  | copy o =>
    change Discv5.EntrySet.ARM64.permitted u _ _ _ _ at grant
    change Discv5.EntrySet.ARM64.Span (copyCode s) o.pc 4 ∧ _
    rw [← copyEq]
    exact ⟨grant.1, by rw [← frame.executable]; exact grant.2.1⟩


theorem ip_child_original_fetch {s t : State} {events : List Discv5.EntrySet.ARM64.Event}
    (entry : Entry s) (v6 : Bool)
    (done : Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t events) :
    ∀ event ∈ events, childFetchGranted s event := by
  intro event member
  apply child_fetch_translated (u := ipLinked s v6) ?_ rfl (ip_child_grants entry v6 done event member)
  exact Frame.fromStack (spilled_frame entry 6 (by decide))

theorem udp_child_original_fetch {initial before mid t : State} {v6 : Bool}
    {events : List Discv5.EntrySet.ARM64.Event} (entry : Entry initial)
    (ip : IPDone initial before v6) (stored : StoredPort initial before mid v6)
    (done : Discv5.EntrySet.ARM64.Completed (udpLinked initial mid) t events) :
    ∀ event ∈ events, childFetchGranted initial event := by
  intro event member
  apply child_fetch_translated (u := udpLinked initial mid) ?_ rfl
    (udp_child_grants entry ip stored done event member)
  exact stored.frame

/-- Child accesses retain original read permissions and complete write
permissions; lazy-free and region containment are separate obligations. -/
def childDataPermissions (s : State) : Discv5.EntrySet.ARM64.Event → Prop
  | .caller o | .copy o =>
    (∀ a w, o.read = some (a, w) → s.mem.allPerm (·.r) a w = true) ∧
    (∀ a w, o.write = some (a, w) → s.mem.canWrite a w = true)

theorem child_data_permissions {s u : State} (frame : Frame s u.mem)
    {event : Discv5.EntrySet.ARM64.Event}
    (grant : Discv5.EntrySet.ARM64.Granted u event) : childDataPermissions s event := by
  cases event with
  | caller o =>
    change Discv5.EntrySet.ARM64.permitted u _ _ _ _ at grant
    constructor
    · intro a w read
      have readable := (grant.2.2.1 a w read).2
      have perm := (Bool.and_eq_true_iff.mp readable).1
      rw [frame.allPerm] at perm
      exact perm
    · intro a w written
      have writable := (grant.2.2.2 a w written).2
      simpa [Memory.canWrite, frame.allPerm] using writable
  | copy o =>
    change Discv5.EntrySet.ARM64.permitted u _ _ _ _ at grant
    constructor
    · intro a w read
      have readable := (grant.2.2.1 a w read).2
      have perm := (Bool.and_eq_true_iff.mp readable).1
      rw [frame.allPerm] at perm
      exact perm
    · intro a w written
      have writable := (grant.2.2.2 a w written).2
      simpa [Memory.canWrite, frame.allPerm] using writable

/-- A byte contained in an original read region has its original read grant. -/
theorem contained_read_byte {s : State} (entry : Entry s) (r : Region)
    (member : r ∈ readRegions s) {a : Address} (inside : r.Contains a) :
    s.mem.canRead a 1 = true := by
  let off := a.toNat - r.base.toNat
  have fit : off + 1 ≤ r.size := by
    change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
    dsimp [off]; omega
  have eq : r.base + BitVec.ofNat 64 off = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have bound := a.isLt
    change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
    dsimp [off]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat - r.base.toNat < 2^64)]
    rw [Nat.add_sub_of_le inside.1, Nat.mod_eq_of_lt bound]
  simpa only [eq] using (read_slice_granted entry r member off 1 fit).2

/-- Pointwise readable bytes yield a readable native access, including empty reads. -/
theorem readable_points (m : Memory) (a : Address) (width : Nat)
    (points : ∀ i < width, m.canRead (a + BitVec.ofNat 64 i) 1 = true) :
    m.canRead a width = true := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first := points 0 (by omega)
    simp only [BitVec.add_zero, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true] at first
    have rest : m.canRead (a + 1#64) width = true := by
      apply ih
      intro i bound
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact points (1+i) (by omega)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true] at rest ⊢
    exact ⟨⟨first.1, rest.1⟩, ⟨first.2, rest.2⟩⟩

theorem contained_read_span {s : State} (entry : Entry s) (r : Region)
    (member : r ∈ readRegions s) {a : Address} {width : Nat}
    (span : Discv5.EntrySet.ARM64.Span r a width) : s.mem.canRead a width = true := by
  apply readable_points
  intro i bound
  exact contained_read_byte entry r member (span i bound)

/-- Region inclusion needed to lift a verified child's access grants. -/
def childRegionsIncluded (s u : State) : Prop :=
  (∀ r ∈ Discv5.EntrySet.ARM64.readRegions u,
    ∃ outer ∈ readRegions s, ∀ a, r.Contains a → outer.Contains a) ∧
  (∀ r ∈ Discv5.EntrySet.ARM64.writeRegions u,
    ∃ outer ∈ writeRegions s, ∀ a, r.Contains a → outer.Contains a)

theorem child_grant_translated {s u : State} (entry : Entry s) (frame : Frame s u.mem)
    (pc : u.pc = entrySetPC s.pc) (regions : childRegionsIncluded s u)
    {event : Discv5.EntrySet.ARM64.Event}
    (grant : Discv5.EntrySet.ARM64.Granted u event) : childGranted s event := by
  have fetch := child_fetch_translated frame pc grant
  have data := child_data_permissions frame grant
  cases event with
  | caller o =>
    change Discv5.EntrySet.ARM64.permitted u _ _ _ _ at grant
    change Discv5.EntrySet.ARM64.Span _ _ _ ∧ _ at fetch
    change (∀ a w, o.read = some (a,w) → _) ∧ _ at data
    refine ⟨fetch.1, fetch.2, ?_, ?_⟩
    · intro a w read
      obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.1 a w read
      obtain ⟨outer, outerMember, subset⟩ := regions.1 r member
      have included : Discv5.EntrySet.ARM64.Span outer a w := fun i hi => subset _ (span i hi)
      exact ⟨⟨outer, outerMember, included⟩, contained_read_span entry outer outerMember included⟩
    · intro a w write
      obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.2 a w write
      obtain ⟨outer, outerMember, subset⟩ := regions.2 r member
      exact ⟨⟨outer, outerMember, fun i hi => subset _ (span i hi)⟩, data.2 a w write⟩
  | copy o =>
    change Discv5.EntrySet.ARM64.permitted u _ _ _ _ at grant
    change Discv5.EntrySet.ARM64.Span _ _ _ ∧ _ at fetch
    change (∀ a w, o.read = some (a,w) → _) ∧ _ at data
    refine ⟨fetch.1, fetch.2, ?_, ?_⟩
    · intro a w read
      obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.1 a w read
      obtain ⟨outer, outerMember, subset⟩ := regions.1 r member
      have included : Discv5.EntrySet.ARM64.Span outer a w := fun i hi => subset _ (span i hi)
      exact ⟨⟨outer, outerMember, included⟩, contained_read_span entry outer outerMember included⟩
    · intro a w write
      obtain ⟨⟨r, member, span⟩, _⟩ := grant.2.2.2 a w write
      obtain ⟨outer, outerMember, subset⟩ := regions.2 r member
      exact ⟨⟨outer, outerMember, fun i hi => subset _ (span i hi)⟩, data.2 a w write⟩

theorem child_regions_included {s u : State} (sp : u.sp = localSP s)
    (ptr : u.readReg64 .x0 = s.readReg64 .x0)
    (key : ∃ r ∈ readRegions s, ∀ a, (Discv5.EntrySet.ARM64.keyLoan u).Contains a → r.Contains a)
    (value : ∃ r ∈ readRegions s, ∀ a, (Discv5.EntrySet.ARM64.valueLoan u).Contains a → r.Contains a) :
    childRegionsIncluded s u := by
  have stackEq := child_stack_eq sp
  have tableEq := table_eq ptr
  have stackSub : ∀ a, (Discv5.EntrySet.ARM64.stack u).Contains a → (stack s).Contains a := by
    rw [stackEq]
    intro a inside
    change ((stack s).base + 0#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base + 0#64).toNat + 96 at inside
    rw [BitVec.add_zero] at inside
    exact ⟨inside.1, by change a.toNat < (stack s).base.toNat + 208; omega⟩
  constructor
  · intro r member
    simp only [Discv5.EntrySet.ARM64.readRegions, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨stack s, by simp [readRegions], stackSub⟩
    · exact ⟨table s, by simp [readRegions], by rw [tableEq]; exact fun _ h => h⟩
    · exact key
    · exact value
  · intro r member
    simp only [Discv5.EntrySet.ARM64.writeRegions, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨stack s, by simp [writeRegions], stackSub⟩
    · exact ⟨table s, by simp [writeRegions], by rw [tableEq]; exact fun _ h => h⟩

theorem ip_child_original_grants {s t : State} {events : List Discv5.EntrySet.ARM64.Event}
    (entry : Entry s) (v6 : Bool)
    (done : Discv5.EntrySet.ARM64.Completed (ipLinked s v6) t events) :
    ∀ event ∈ events, childGranted s event := by
  have args := ip_registers s v6
  have keyMember : ipKey s v6 ∈ readRegions s := by
    cases v6 <;> simp [readRegions, ipKey, literals, literalBindings, literalRegion]
  have regions : childRegionsIncluded s (ipLinked s v6) := by
    apply child_regions_included rfl args.1
    · rw [args.2.1]
      exact ⟨ipKey s v6, keyMember, fun _ h => h⟩
    · rw [args.2.2]
      refine ⟨endpointRegion s, by simp [readRegions], ?_⟩
      intro a inside
      exact piece_contains (entry.readValid _ (by simp [readRegions]))
        (by cases v6 <;> change _ ≤ 32 <;> decide) inside
  intro event member
  exact child_grant_translated (u := ipLinked s v6) entry (Frame.fromStack (spilled_frame entry 6 (by decide))) rfl regions
    (ip_child_grants entry v6 done event member)

theorem udp_child_original_grants {initial before mid t : State} {v6 : Bool}
    {events : List Discv5.EntrySet.ARM64.Event} (entry : Entry initial)
    (ip : IPDone initial before v6) (stored : StoredPort initial before mid v6)
    (done : Discv5.EntrySet.ARM64.Completed (udpLinked initial mid) t events) :
    ∀ event ∈ events, childGranted initial event := by
  have args := udp_registers stored
  have keyMember : udpKey initial v6 ∈ readRegions initial := by
    cases v6 <;> simp [readRegions, udpKey, literals, literalBindings, literalRegion]
  have regions : childRegionsIncluded initial (udpLinked initial mid) := by
    apply child_regions_included (u := udpLinked initial mid) stored.sp args.1
    · rw [args.2.1]
      exact ⟨udpKey initial v6, keyMember, fun _ h => h⟩
    · rw [args.2.2]
      exact ⟨stack initial, by simp [readRegions], fun _ inside => port_buffer_stack entry inside⟩
  intro event member
  exact child_grant_translated (u := udpLinked initial mid) entry stored.frame rfl regions
    (udp_child_grants entry ip stored done event member)

@[simp] theorem all_nested_append (s : State) (a b : List Event) :
    AllNested s (a ++ b) ↔ AllNested s a ∧ AllNested s b := by
  constructor
  · intro all
    exact ⟨fun e h => all e (List.mem_append_left b h), fun e h => all e (List.mem_append_right a h)⟩
  · rintro ⟨left, right⟩ e member
    rcases List.mem_append.mp member with h | h
    · exact left e h
    · exact right e h

@[simp] theorem all_nested_cons (s : State) (e : Event) (tail : List Event) :
    AllNested s (e :: tail) ↔ nestedGranted s e ∧ AllNested s tail := by simp [AllNested]

@[simp] theorem all_nested_nil (s : State) : AllNested s [] := by simp [AllNested]

@[simp] theorem all_nested_marked (s : State) (sites : List Site) :
    AllNested s (sites.map (marked s)) := by
  intro e member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  trivial

theorem all_nested_entry (s : State) (events : List Discv5.EntrySet.ARM64.Event)
    (grants : ∀ e ∈ events, childGranted s e) : AllNested s (events.map Event.entrySet) := by
  simpa [AllNested, nestedGranted] using grants

theorem all_nested_store {s : State} (entry : Entry s)
    (events : List Discv5.StoreBE.ARM64.Observation)
    (trace : events = Discv5.StoreBE.ARM64.publicTrace (storeBEPC s.pc)
      (portBuffer s).base (portBuffer s).size) : AllNested s (events.map Event.storeBE) := by
  intro e member
  obtain ⟨e, member, rfl⟩ := List.mem_map.mp member
  apply store_trace_granted entry
  simpa [trace] using member

@[simp] theorem nested_marked (s : State) (i : Site) : nestedGranted s (marked s i) := by
  trivial

@[simp] theorem nested_setup (s : State) : AllNested s (setupEvents s) := by
  simp [AllNested, setupEvents, saveEvents, marked, nestedGranted]

@[simp] theorem nested_dispatch (s : State) : AllNested s (dispatchEvents s) := by
  by_cases h : family s = 4#64 <;> simp [AllNested, dispatchEvents, h, marked, nestedGranted]

@[simp] theorem nested_ip (s : State) (v6 : Bool) : AllNested s (ipPrefixEvents s v6) := by
  unfold ipPrefixEvents
  rw [all_nested_append]
  constructor
  · intro e member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact nested_marked s _
  · simp [AllNested, marked, nestedGranted]

@[simp] theorem nested_port_setup (s : State) (v6 : Bool) : AllNested s (portSetupEvents s v6) := by
  exact all_nested_marked s _

@[simp] theorem nested_port_decision (s : State) : AllNested s (portDecisionEvents s) := by
  simp [AllNested, portDecisionEvents, marked, nestedGranted]

@[simp] theorem nested_finish (s : State) : AllNested s (finishTrace s) := by
  simp [AllNested, finishTrace, restoreTrace, marked, nestedGranted]

theorem positive_nested_granted {s t : State} {events : List Event} (entry : Entry s)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (nonzero : port s ≠ 0#64) (done : Completed s t events) : AllNested s events := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨_, firstEvents, first, ip, _, firstDone⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨_, storeEvents, be, stored, _, storeTrace⟩ := store_port entry _root_.ARM64.discv5_store_be.equal v6 ip nonzero
  obtain ⟨_, lastEvents, udp, changed, _, lastDone⟩ := udp_call entry _root_.ARM64.discv5_entry_set.equal ip stored nonzero
  obtain ⟨last, tail, pc, live, _, _, _, _⟩ := positive_finish entry known nonzero changed
  have path := (prologue entry).append (config.append (dispatched.append (first.append (be.append (udp.append tail)))))
  have complete : Completed s last _ := ⟨path, pc, live⟩
  rw [(completed_unique entry done complete).2]
  simp only [all_nested_append, all_nested_cons, all_nested_nil, all_nested_marked, nested_setup, nested_dispatch, nested_ip, nested_port_setup, nested_port_decision, nested_finish, nested_marked, and_true, true_and]
  repeat' first
    | exact all_nested_entry s firstEvents (ip_child_original_grants entry v6 firstDone)
    | exact all_nested_entry s lastEvents (udp_child_original_grants entry ip stored lastDone)
    | exact all_nested_store entry storeEvents storeTrace
    | apply And.intro
    | rfl

theorem zero_nested_granted {s t : State} {events : List Event} (entry : Entry s)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (zero : port s = 0#64) (done : Completed s t events) : AllNested s events := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨_, firstEvents, first, ip, _, firstDone⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨last, tail, pc, live, _, _, _, _⟩ := zero_port_finish entry v6 known zero ip
  have path := (prologue entry).append (config.append (dispatched.append (first.append tail)))
  have complete : Completed s last _ := ⟨path, pc, live⟩
  rw [(completed_unique entry done complete).2]
  simp only [all_nested_append, all_nested_cons, all_nested_nil, nested_setup, nested_dispatch, nested_ip, nested_port_setup, nested_port_decision, nested_finish, nested_marked, and_true, true_and]
  exact all_nested_entry s firstEvents (ip_child_original_grants entry v6 firstDone)

theorem unknown_nested_granted {s t : State} {events : List Event} (entry : Entry s)
    (four : family s ≠ 4#64) (six : family s ≠ 6#64) (done : Completed s t events) : AllNested s events := by
  obtain ⟨_, complete, _, _, _, _⟩ := unknown_family entry four six
  rw [(completed_unique entry done complete).2]
  simp only [unknownTrace, all_nested_append, all_nested_cons, all_nested_nil, nested_setup,
    nested_dispatch, nested_finish, nested_marked, and_true]

theorem nested_granted {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) : AllNested s events := by
  by_cases four : family s = 4#64
  · by_cases zero : port s = 0#64
    · exact zero_nested_granted entry false four zero done
    · exact positive_nested_granted entry false four zero done
  · by_cases six : family s = 6#64
    · by_cases zero : port s = 0#64
      · exact zero_nested_granted entry true six zero done
      · exact positive_nested_granted entry true six zero done
    · exact unknown_nested_granted entry four six done

/-- Every caller and linked child retirement is authorized by the original entry. -/
theorem all_retirements_granted {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) : AllDirect s events ∧ AllNested s events :=
  ⟨direct_granted entry done, nested_granted entry done⟩

end Discv5.SetEndpoint.ARM64
