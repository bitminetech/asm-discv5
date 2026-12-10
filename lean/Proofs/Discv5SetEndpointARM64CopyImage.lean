import Proofs.Discv5SetEndpointARM64Native

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

def GoodEntryTrace (events : List Discv5.EntrySet.ARM64.Event) : Prop :=
  ∀ e ∈ events, entryCopyImage e

@[simp] theorem good_append (a b : List Discv5.EntrySet.ARM64.Event) :
    GoodEntryTrace (a ++ b) ↔ GoodEntryTrace a ∧ GoodEntryTrace b := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left b he), fun e he => h e (List.mem_append_right a he)⟩
  · rintro ⟨ha,hb⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact ha e he
    · exact hb e he

@[simp] theorem good_cons (e : Discv5.EntrySet.ARM64.Event) (es : List Discv5.EntrySet.ARM64.Event) :
    GoodEntryTrace (e :: es) ↔ entryCopyImage e ∧ GoodEntryTrace es := by simp [GoodEntryTrace]

@[simp] theorem good_nil : GoodEntryTrace [] := by simp [GoodEntryTrace]

@[simp] theorem good_callers (xs : List Discv5.Bucket.ARM64.Access) :
    GoodEntryTrace (xs.map Discv5.EntrySet.ARM64.Event.caller) := by simp [GoodEntryTrace, entryCopyImage]

@[simp] theorem good_marked (s : State) (sites : List Discv5.EntrySet.ARM64.Site) :
    GoodEntryTrace (sites.map (Discv5.EntrySet.ARM64.marked s)) := by
  simp [GoodEntryTrace, Discv5.EntrySet.ARM64.marked, entryCopyImage]

theorem copy_word_good (base dst src : Address) (n : Nat) :
    GoodEntryTrace ((Discv5.Copy.ARM64.wordTrace base dst src n).map Discv5.EntrySet.ARM64.Event.copy) := by
  induction n generalizing dst src with
  | zero => simp [GoodEntryTrace, entryCopyImage, Discv5.Copy.ARM64.wordTrace, Discv5.Copy.ARM64.instructions]
  | succ n ih =>
    simp only [Discv5.Copy.ARM64.wordTrace, List.map_append, good_append]
    exact ⟨by simp [Discv5.Copy.ARM64.wordSites, GoodEntryTrace, entryCopyImage,
      Discv5.Copy.ARM64.instructions], ih _ _⟩

theorem copy_byte_good (base dst src : Address) (n : Nat) :
    GoodEntryTrace ((Discv5.Copy.ARM64.byteTrace base dst src n).map Discv5.EntrySet.ARM64.Event.copy) := by
  induction n generalizing dst src with
  | zero => simp [GoodEntryTrace, entryCopyImage, Discv5.Copy.ARM64.byteTrace,
      Discv5.Copy.ARM64.instructions]
  | succ n ih =>
    simp only [Discv5.Copy.ARM64.byteTrace, List.map_append, good_append]
    exact ⟨by simp [Discv5.Copy.ARM64.byteSites, GoodEntryTrace, entryCopyImage,
      Discv5.Copy.ARM64.instructions], ih _ _⟩

theorem copy_call_good (base dst src : Address) (n : Nat) :
    GoodEntryTrace ((Discv5.Copy.ARM64.callTrace base dst src n).map Discv5.EntrySet.ARM64.Event.copy) := by
  simp only [Discv5.Copy.ARM64.callTrace, List.map_append, good_append]
  exact ⟨copy_word_good _ _ _ _, copy_byte_good _ _ _ _⟩

theorem key_retirement_good (s : State) (a b : Address) (left right : List UInt8) (i n : Nat) :
    GoodEntryTrace (Discv5.EntrySet.ARM64.keyRetirement s a b left right i n) := by
  induction n generalizing i with
  | zero =>
    simp only [Discv5.EntrySet.ARM64.keyRetirement]
    split <;> exact good_marked _ _
  | succ n ih =>
    simp only [Discv5.EntrySet.ARM64.keyRetirement, good_append, good_marked, true_and]
    constructor
    · simp [GoodEntryTrace, Discv5.EntrySet.ARM64.byteCompareEvents, entryCopyImage]
    · split
      · simp only [good_append, good_cons, good_nil, Discv5.EntrySet.ARM64.marked, entryCopyImage, true_and]
        exact ih _
      · exact good_nil

theorem table_retirement_good (s : State) (key : List UInt8) (i : Nat) (rows : List (List UInt8)) :
    GoodEntryTrace (Discv5.EntrySet.ARM64.tableRetirement s key i rows) := by
  induction rows generalizing i with
  | nil => simp [Discv5.EntrySet.ARM64.tableRetirement, GoodEntryTrace, Discv5.EntrySet.ARM64.marked, entryCopyImage]
  | cons old rest ih =>
    simp only [Discv5.EntrySet.ARM64.tableRetirement, good_append, good_marked]
    repeat' first
      | exact key_retirement_good _ _ _ _ _ _ _
      | exact good_marked _ _
      | exact good_nil
      | solve | split <;> simp only [good_append, good_cons, good_nil,
          Discv5.EntrySet.ARM64.marked, entryCopyImage, true_and, and_true] <;> first | exact ih _ | trivial
      | simp only [good_cons, good_nil, Discv5.EntrySet.ARM64.marked, entryCopyImage, true_and, and_true]
      | apply And.intro

theorem shift_retirement_good (s : State) (top n : Nat) :
    GoodEntryTrace (Discv5.EntrySet.ARM64.shiftRetirement s top n) := by
  induction n generalizing top with
  | zero => simp [Discv5.EntrySet.ARM64.shiftRetirement, GoodEntryTrace, Discv5.EntrySet.ARM64.marked, entryCopyImage]
  | succ n ih =>
    simp only [Discv5.EntrySet.ARM64.shiftRetirement, good_append, good_marked,
      good_cons, good_nil, Discv5.EntrySet.ARM64.marked, entryCopyImage, true_and, and_true]
    exact ⟨copy_call_good _ _ _ _, ih _⟩


theorem install_good (s : State) (i : Nat) :
    GoodEntryTrace (Discv5.EntrySet.ARM64.installTrace s i) := by
  simp only [Discv5.EntrySet.ARM64.installTrace, good_append, good_cons, good_nil, good_marked,
    entryCopyImage, true_and, and_true]
  exact ⟨copy_call_good _ _ _ _, copy_call_good _ _ _ _⟩

theorem place_good (s : State) (i : Nat) :
    GoodEntryTrace (Discv5.EntrySet.ARM64.placeRetirement s i) := by
  simp only [Discv5.EntrySet.ARM64.placeRetirement, good_append, good_marked, true_and]
  exact install_good s i

theorem reserve_good (s : State) (i : Nat) :
    GoodEntryTrace (Discv5.EntrySet.ARM64.reserveRetirement s i) := by
  unfold Discv5.EntrySet.ARM64.reserveRetirement
  split
  · exact good_marked _ _
  · simp only [good_append, good_marked, true_and]
    exact shift_retirement_good _ _ _
theorem entry_trace_copy_image {s t : State} {events : List Discv5.EntrySet.ARM64.Event}
    (entry : Discv5.EntrySet.ARM64.Entry s) (done : Discv5.EntrySet.ARM64.Completed s t events) :
    GoodEntryTrace events := by
  obtain ⟨u, trace, run⟩ := Discv5.EntrySet.ARM64.executed _root_.ARM64.discv5_copy.equal entry
  obtain ⟨rfl, rfl⟩ := Discv5.EntrySet.ARM64.completed_unique entry run.completed done
  rw [run.trace]
  -- The exact native trace consists of caller events and checked copy traces.
  simp only [good_append]
  constructor
  · unfold Discv5.EntrySet.ARM64.bodyRetirement Discv5.EntrySet.ARM64.scanRetirement
    simp only [good_append]
    constructor
    · simp only [Discv5.EntrySet.ARM64.prepareTrace, good_append, good_callers, good_marked,
        good_cons, good_nil, Discv5.EntrySet.ARM64.marked, entryCopyImage, true_and, and_true]
      exact table_retirement_good _ _ _ _
    · generalize h : Discv5.EntrySet.decideUpdate (Discv5.EntrySet.ARM64.oldEntries s)
        (Discv5.EntrySet.ARM64.input s).key = outcome
      cases outcome with
      | full =>
        by_cases k : Discv5.EntrySet.ARM64.chosen s = Discv5.EntrySet.ARM64.count s
        · simp only [if_pos k]
          exact good_marked _ _
        · simp only [if_neg k]
          exact good_marked _ _
      | replaced i => exact place_good s i
      | inserted i =>
        simp only [good_append, good_cons, good_nil, Discv5.EntrySet.ARM64.marked,
          entryCopyImage, true_and, and_true]
        exact ⟨reserve_good _ _, place_good _ _⟩

  · simp only [Discv5.EntrySet.ARM64.finalRetirement, good_append, good_callers, and_true]
    split <;> simp [GoodEntryTrace, Discv5.EntrySet.ARM64.marked, entryCopyImage]

def AllCopyImage (events : List Event) : Prop := ∀ event ∈ events, eventCopyImage event

@[simp] theorem copy_image_append (a b : List Event) :
    AllCopyImage (a ++ b) ↔ AllCopyImage a ∧ AllCopyImage b := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left b he), fun e he => h e (List.mem_append_right a he)⟩
  · rintro ⟨ha,hb⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact ha e he
    · exact hb e he

@[simp] theorem copy_image_cons (e : Event) (es : List Event) :
    AllCopyImage (e :: es) ↔ eventCopyImage e ∧ AllCopyImage es := by simp [AllCopyImage]

@[simp] theorem copy_image_nil : AllCopyImage [] := by simp [AllCopyImage]

@[simp] theorem copy_image_marked (s : State) (i : Site) : eventCopyImage (marked s i) := by trivial

@[simp] theorem copy_image_marked_list (s : State) (sites : List Site) :
    AllCopyImage (sites.map (marked s)) := by
  intro event member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  trivial

@[simp] theorem copy_image_setup (s : State) : AllCopyImage (setupEvents s) := by
  simp [AllCopyImage, setupEvents, saveEvents, marked, eventCopyImage]

@[simp] theorem copy_image_dispatch (s : State) : AllCopyImage (dispatchEvents s) := by
  by_cases h : family s = 4#64 <;> simp [AllCopyImage, dispatchEvents, h, marked, eventCopyImage]

@[simp] theorem copy_image_ip (s : State) (v6 : Bool) : AllCopyImage (ipPrefixEvents s v6) := by
  unfold ipPrefixEvents
  rw [copy_image_append]
  constructor
  · intro e member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    trivial
  · simp [AllCopyImage, marked, eventCopyImage]

@[simp] theorem copy_image_port (s : State) (v6 : Bool) : AllCopyImage (portSetupEvents s v6) :=
  copy_image_marked_list s _

@[simp] theorem copy_image_decision (s : State) : AllCopyImage (portDecisionEvents s) := by
  simp [AllCopyImage, portDecisionEvents, marked, eventCopyImage]

@[simp] theorem copy_image_finish (s : State) : AllCopyImage (finishTrace s) := by
  simp [AllCopyImage, finishTrace, restoreTrace, marked, eventCopyImage]

@[simp] theorem copy_image_store (es : List Discv5.StoreBE.ARM64.Observation) :
    AllCopyImage (es.map Event.storeBE) := by simp [AllCopyImage, eventCopyImage]

theorem copy_image_entry (es : List Discv5.EntrySet.ARM64.Event) (good : GoodEntryTrace es) :
    AllCopyImage (es.map Event.entrySet) := by simpa [AllCopyImage, eventCopyImage, GoodEntryTrace] using good

theorem positive_copy_image {s t : State} {events : List Event} (entry : Entry s)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (nonzero : port s ≠ 0#64) (done : Completed s t events) : AllCopyImage events := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨_, firstEvents, first, ip, _, firstDone⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨_, storeEvents, be, stored, _, _⟩ := store_port entry _root_.ARM64.discv5_store_be.equal v6 ip nonzero
  obtain ⟨_, lastEvents, udp, changed, _, lastDone⟩ := udp_call entry _root_.ARM64.discv5_entry_set.equal ip stored nonzero
  obtain ⟨last, tail, pc, live, _, _, _, _⟩ := positive_finish entry known nonzero changed
  have path := (prologue entry).append (config.append (dispatched.append (first.append (be.append (udp.append tail)))))
  have complete : Completed s last _ := ⟨path, pc, live⟩
  rw [(completed_unique entry done complete).2]
  simp only [copy_image_append, copy_image_cons, copy_image_nil, copy_image_marked_list,
    copy_image_setup, copy_image_dispatch, copy_image_ip, copy_image_port, copy_image_decision,
    copy_image_finish, copy_image_marked, copy_image_store, and_true, true_and]
  exact ⟨copy_image_entry firstEvents (entry_trace_copy_image (ip_entry entry v6) firstDone),
    copy_image_entry lastEvents (entry_trace_copy_image (udp_entry entry ip stored) lastDone)⟩

theorem zero_copy_image {s t : State} {events : List Event} (entry : Entry s)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (zero : port s = 0#64) (done : Completed s t events) : AllCopyImage events := by
  obtain ⟨config, ca⟩ := configure entry
  obtain ⟨dispatched, cb⟩ := dispatch entry ca
  obtain ⟨_, firstEvents, first, ip, _, firstDone⟩ := address_call entry _root_.ARM64.discv5_entry_set.equal v6 known cb
  obtain ⟨last, tail, pc, live, _, _, _, _⟩ := zero_port_finish entry v6 known zero ip
  have path := (prologue entry).append (config.append (dispatched.append (first.append tail)))
  have complete : Completed s last _ := ⟨path, pc, live⟩
  rw [(completed_unique entry done complete).2]
  simp only [copy_image_append, copy_image_cons, copy_image_nil,
    copy_image_setup, copy_image_dispatch, copy_image_ip, copy_image_port, copy_image_decision,
    copy_image_finish, copy_image_marked, and_true, true_and]
  exact copy_image_entry firstEvents (entry_trace_copy_image (ip_entry entry v6) firstDone)

theorem completed_copy_image {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) : AllCopyImage events := by
  by_cases four : family s = 4#64
  · by_cases zero : port s = 0#64
    · exact zero_copy_image entry false four zero done
    · exact positive_copy_image entry false four zero done
  · by_cases six : family s = 6#64
    · by_cases zero : port s = 0#64
      · exact zero_copy_image entry true six zero done
      · exact positive_copy_image entry true six zero done
    · obtain ⟨_, complete, _, _, _, _⟩ := unknown_family entry four six
      rw [(completed_unique entry done complete).2]
      simp only [unknownTrace, copy_image_append, copy_image_cons, copy_image_nil,
        copy_image_setup, copy_image_dispatch, copy_image_finish, copy_image_marked, and_true]

/-- Every completed path expands to actual machine retirements, including the
entry_set, copy and store_be instructions at their linked code addresses. -/
theorem native_retires {s t : State} {events : List Event} (entry : Entry s)
    (done : Completed s t events) :
    AccessRetires s.pc (continuation s) s (events.map eventAccess) t :=
  native_retires_of_copy_image entry done (completed_copy_image entry done)

/-- Real linked-program machine steps, stopping on first arrival at return. -/
theorem native_step_unique (base : Address) {s a b : State}
    (left : Step (program base) s a) (right : Step (program base) s b) : a = b := by
  cases left <;> cases right <;>
    simp_all [program, Program.externAt?, Program.hookAtOff?, Program.ofWords]

theorem AccessRetires.prefix {base stop : Address} {s u t : State} {events : List Discv5.Bucket.ARM64.Access} {n : Nat}
    (whole : AccessRetires base stop s events t) (atStop : t.pc = stop)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) :
    AccessRetires base stop s (events.take n) u := by
  induction whole generalizing n u with
  | done =>
    cases segment with
    | done => exact .done _
    | next away => exact (away atStop).elim
  | @next current final trace initialAway i supported live fetch rest ih =>
    cases segment with
    | done => exact .done _
    | @next k current next u away step more =>
      cases native_step_unique base (.exec live fetch) step
      simpa using AccessRetires.next away i supported live fetch (ih atStop more)

/-- Every real machine prefix, even inside nested children, has the exact
prefix of the complete verified native access sequence. -/
theorem actual_native_prefix {s t u : State} {events : List Event} {n : Nat}
    (entry : Entry s) (done : Completed s t events)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    AccessRetires s.pc (continuation s) s ((events.map eventAccess).take n) u :=
  (native_retires entry done).prefix done.2.1 segment

theorem AccessRetires.counted {base stop : Address} {s t : State}
    {events : List Discv5.Bucket.ARM64.Access} (run : AccessRetires base stop s events t) :
    RetiresUntil (program base) (fun st => st.pc = stop) events.length s t := by
  induction run with
  | done => exact .done _
  | next away i supported live fetch tail ih => exact .next away (.exec live fetch) ih

theorem native_prefix_extends {base stop : Address} {s u t : State} {n : Nat}
    (finished : RetiresUntil (program base) (fun st => st.pc = stop) n s t)
    (atStop : t.pc = stop) {k : Nat}
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) k s u) :
    ∃ remaining, k + remaining = n ∧ RetiresUntil (program base) (fun st => st.pc = stop) remaining u t := by
  induction finished generalizing k u with
  | done =>
    cases segment with
    | done => exact ⟨0, rfl, .done _⟩
    | next away => exact (away atStop).elim
  | @next n current next final away first rest ih =>
    cases segment with
    | done => exact ⟨n+1, by omega, .next away first rest⟩
    | @next k current other u _ second more =>
      cases native_step_unique base first second
      obtain ⟨remaining, count, tail⟩ := ih atStop more
      exact ⟨remaining, by omega, tail⟩

/-- The retirement bound and progress apply to the actual linked machine,
not merely a replay that treats helper calls as single transitions. -/
theorem actual_native_bounded_progress {s : State} (entry : Entry s) :
    ∃ t events, Completed s t events ∧ events.length ≤ 13200 ∧
      RetiresUntil (program s.pc) (fun st => st.pc = continuation s) events.length s t ∧
      ∀ n u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
        ∃ remaining, n + remaining ≤ 13200 ∧
          RetiresUntil (program s.pc) (fun st => st.pc = continuation s) remaining u t := by
  obtain ⟨t, events, run⟩ := checked_run entry
  have finished := (native_retires entry run.completed).counted
  simp only [List.length_map] at finished
  refine ⟨t, events, run.completed, run.bound, finished, ?_⟩
  intro n u segment
  obtain ⟨remaining, count, tail⟩ := native_prefix_extends finished run.completed.2.1 segment
  have bound := run.bound
  exact ⟨remaining, by omega, tail⟩

theorem actual_prefix_original_grants {s t u : State} {events : List Event} {n : Nat}
    (entry : Entry s) (done : Completed s t events)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    AccessRetires s.pc (continuation s) s ((events.map eventAccess).take n) u ∧
    ∀ access ∈ (events.map eventAccess).take n,
      ∃ event ∈ events, eventAccess event = access ∧ directGranted s event ∧ nestedGranted s event := by
  refine ⟨actual_native_prefix entry done segment, ?_⟩
  have grants := all_retirements_granted entry done
  intro access member
  have inFull := List.mem_of_mem_take member
  obtain ⟨event, inEvents, eq⟩ := List.mem_map.mp inFull
  exact ⟨event, inEvents, eq, grants.1 event inEvents, grants.2 event inEvents⟩

end Discv5.SetEndpoint.ARM64
