import Proofs.Discv5RequestMatchARM64Run

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in setupTrace read_from_byte_grants savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_perm)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

private theorem caller_fetch {s : State} (entry : Entry s) (site : Site) :
    (∀ i < 4, CodeRegion s (sitePC s.pc site + BitVec.ofNat 64 i)) ∧
    s.mem.canExec (sitePC s.pc site) 4 = true := by
  refine ⟨?_, (entry.callerImage site).2.1⟩
  intro i inside
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Or.inl (offset_in entry.callerValid (by change 4 * site.val + i < 200; have := site.isLt; omega))

private theorem event_grant {s : State} (entry : Entry s) (site : Site) : Granted s (event s.pc site) := by
  have fetch := caller_fetch entry site
  exact ⟨fetch.1, fetch.2, fun _ _ h => by contradiction, fun _ _ h => by contradiction⟩

private def pushEvent (s : State) (site : Site) (off : Nat) : Access :=
  ⟨sitePC s.pc site, none, some ((stack s).base + BitVec.ofNat 64 off, 16)⟩

private def popEvent (s : State) (site : Site) (off : Nat) : Access :=
  ⟨sitePC s.pc site, some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩

private theorem stack_inside {s : State} (entry : Entry s) {off w : Nat} (fit : off + w ≤ 96)
    (i : Nat) (inside : i < w) :
    (stack s).Contains ((stack s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change off + i < 96; omega)

private theorem push_grant {s : State} (entry : Entry s) (site : Site) (off : Nat)
    (fit : off + 16 ≤ 96) : Granted s (pushEvent s site off) := by
  have fetch := caller_fetch entry site
  refine ⟨fetch.1, fetch.2, fun _ _ h => by contradiction, ?_⟩
  intro a w signature
  have eq : some ((stack s).base + BitVec.ofNat 64 off, 16) = some (a, w) := signature
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨stack_grant entry [] off 16 fit, stack_inside entry fit⟩

private theorem pop_grant {s : State} (entry : Entry s) (site : Site) (off : Nat)
    (fit : off + 16 ≤ 96) : Granted s (popEvent s site off) := by
  have fetch := caller_fetch entry site
  refine ⟨fetch.1, fetch.2, ?_, fun _ _ h => by contradiction⟩
  intro a w signature
  have eq : some ((stack s).base + BitVec.ofNat 64 off, 16) = some (a, w) := signature
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨?_, fun i inside => Or.inr (Or.inr (Or.inr (Or.inr (stack_inside entry fit i inside))))⟩
  apply read_from_byte_grants
  intro i inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (off + i) (by omega)

private theorem setup_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ setupTrace s) :
    Granted s e := by
  have h : setupTrace s =
      [pushEvent s 0 0, event s.pc 1, pushEvent s 2 16, pushEvent s 3 32,
        pushEvent s 4 48, pushEvent s 5 64, pushEvent s 6 80] := by
    unfold setupTrace pushEvent event sitePC Discv5.Bucket.ARM64.saveTrace
    simp only [show BitVec.ofNat 64 (4 * (0 : Site).val) = 0#64 from rfl, BitVec.add_zero]
    rfl
  rw [h] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact push_grant entry 0 0 (by decide)
  · exact event_grant entry 1
  · exact push_grant entry 2 16 (by decide)
  · exact push_grant entry 3 32 (by decide)
  · exact push_grant entry 4 48 (by decide)
  · exact push_grant entry 5 64 (by decide)
  · exact push_grant entry 6 80 (by decide)

private theorem read_grant {s : State} (entry : Entry s) (site : Site) (address : Address) (bytes : Nat)
    (permit : s.mem.canRead address bytes = true)
    (span : ∀ i < bytes, ReadRegion s (address + BitVec.ofNat 64 i)) :
    Granted s ⟨sitePC s.pc site, some (address, bytes), none⟩ := by
  have fetch := caller_fetch entry site
  refine ⟨fetch.1, fetch.2, ?_, fun _ _ eq => by contradiction⟩
  intro a w signature
  have eq : some (address, bytes) = some (a, w) := signature
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨permit, span⟩

private theorem context_grant {s : State} (entry : Entry s) :
    Granted s ⟨sitePC s.pc 11, some (context s, 8), none⟩ :=
  read_grant entry 11 _ _ entry.contextRead (fun _ hi => .inl (offset_in (context_valid entry) hi))

private theorem prepare_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ prepareTrace s) :
    Granted s e := by
  rcases List.mem_append.mp listed with head | tail
  · exact setup_granted entry head
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact event_grant entry 7
    · exact event_grant entry 8
    · exact event_grant entry 9
    · exact event_grant entry 10
    · exact context_grant entry
    · exact event_grant entry 12
    · exact event_grant entry 13
    · exact event_grant entry 14
    · exact event_grant entry 15
    · exact event_grant entry 16
    · exact event_grant entry 17

private theorem pop_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ finishTrace s) :
    Granted s e := by
  have h : finishTrace s =
      [popEvent s 43 80, popEvent s 44 64, popEvent s 45 48, popEvent s 46 32,
        popEvent s 47 16, popEvent s 48 0, event s.pc 49] := by
    unfold finishTrace popEvent event restoreTrace restoreEvent Discv5.Bucket.ARM64.slot
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  rw [h] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pop_grant entry 43 80 (by decide)
  · exact pop_grant entry 44 64 (by decide)
  · exact pop_grant entry 45 48 (by decide)
  · exact pop_grant entry 46 32 (by decide)
  · exact pop_grant entry 47 16 (by decide)
  · exact pop_grant entry 48 0 (by decide)
  · exact event_grant entry 49

private def equalOffsets : List Nat :=
  [0] ++ (List.replicate 32 [4,8,12,16,20,24,28]).flatten ++ [4,32,36,40]

private theorem equal_fetch (base l r : Address) :
    (Discv5.Model.ByteEqual.ARM64.callTrace base l r 32).map Prod.fst =
      equalOffsets.map (fun i => base + BitVec.ofNat 64 i) := by
  simp only [Discv5.Model.ByteEqual.ARM64.callTrace, equalOffsets, List.cons_append, List.nil_append, List.map_cons,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem callee_grant {s : State} (entry : Entry s) {index : Nat} (within : index < slotCount)
    (ep : Bool) {e : Access}
    (listed : e ∈ compareEvents s.pc (compareAddress s index ep) (compareQuery s ep)) :
    Granted s e := by
  let p := compareAddress s index ep
  let q := compareQuery s ep
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp listed
  have pcs : r.1 ∈ (Discv5.Model.ByteEqual.ARM64.callTrace (target s.pc) p q 32).map Prod.fst :=
    List.mem_map.mpr ⟨r, inside, rfl⟩
  rw [equal_fetch] at pcs
  obtain ⟨off, atOff, pc⟩ := List.mem_map.mp pcs
  have bounds : ∀ n ∈ equalOffsets, n < 44 ∧ n % 4 = 0 := by decide +kernel
  obtain ⟨codeEnd, aligned⟩ := bounds off atOff
  have slot : 4 * (off / 4) = off := by omega
  have canExec := (entry.calleeImage (off / 4) (by change off / 4 < 11; omega)).2.1
  rw [slot, pc] at canExec
  refine ⟨?_, canExec, ?_, fun _ _ eq => by contradiction⟩
  · intro i hi
    change CodeRegion s (r.1 + BitVec.ofNat 64 i)
    rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Or.inr (offset_in entry.calleeValid (by change off + i < 44; omega))
  · intro a w signature
    have observed : r.2.map (fun a => (a, 1)) = some (a, w) := signature
    obtain ⟨address, addrEq, eq⟩ := Option.map_eq_some_iff.mp observed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have hit : address ∈
        (Discv5.Model.ByteEqual.ARM64.callTrace (target s.pc) p q 32).filterMap Prod.snd :=
      List.mem_filterMap.mpr ⟨r, inside, addrEq⟩
    obtain ⟨j, hj, yes | yes⟩ := (Discv5.Model.ByteEqual.ARM64.callTrace_read_footprint _ _ _ _ 32).mp hit
    · subst address
      have allowed : s.mem.canRead (p + BitVec.ofNat 64 j) 1 = true := by
        cases ep
        · exact table_span_read entry within (off := 0) (width := 32) (by decide) j hj
        · exact table_span_read entry within (off := 72) (width := 32) (by decide) j hj
      refine ⟨allowed, ?_⟩
      intro i hi
      have z : i = 0 := by omega
      subst i
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      cases ep
      · exact table_span entry within (off := 0) (w := 32) (by decide) j hj
      · exact table_span entry within (off := 72) (w := 32) (by decide) j hj
    · subst address
      have allowed : s.mem.canRead (q + BitVec.ofNat 64 j) 1 = true := by
        cases ep
        · exact entry.idRead j hj
        · exact entry.endpointRead j hj
      refine ⟨allowed, ?_⟩
      intro i hi
      have z : i = 0 := by omega
      subst i
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      cases ep
      · exact .inr (.inl (offset_in entry.idValid hj))
      · exact .inr (.inr (.inl (offset_in (endpoint_valid entry) hj)))

private theorem field_grant {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    (site : Site) (off width : Nat) (fit : off + width ≤ slotSize) :
    Granted s (fieldEvent s site index (BitVec.ofNat 64 off) width) :=
  read_grant entry site _ width (read_from_byte_grants _ _ _ (table_span_read entry inside fit))
    (fun i hi => .inr (.inr (.inr (.inl (table_span entry inside fit i hi)))))

private theorem guard_granted {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    {e : Access} (listed : e ∈ guardTrace s index) : Granted s e := by
  unfold guardTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · exact field_grant entry inside 18 124 1 (by decide)
    · exact event_grant entry 19
  · split at tail
    · rcases List.mem_append.mp tail with kind | requestId
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
        rcases kind with rfl | rfl | rfl
        · exact field_grant entry inside 20 125 1 (by decide)
        · exact event_grant entry 21
        · exact event_grant entry 22
      · split at requestId
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at requestId
          rcases requestId with rfl | rfl | rfl
          · exact field_grant entry inside 23 104 8 (by decide)
          · exact event_grant entry 24
          · exact event_grant entry 25
        · contradiction
    · contradiction

private theorem node_granted {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    {e : Access} (listed : e ∈ nodeTrace s index) : Granted s e := by
  unfold nodeTrace at listed
  rcases List.mem_append.mp listed with body | tail
  · rcases List.mem_append.mp body with start | child
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
      rcases start with rfl | rfl | rfl | rfl
      · exact event_grant entry 26
      · exact event_grant entry 27
      · exact event_grant entry 28
      · exact event_grant entry 29
    · exact callee_grant entry inside false child
  · obtain rfl := List.mem_singleton.mp tail
    exact event_grant entry 30

private theorem endpoint_granted {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    {e : Access} (listed : e ∈ endpointTrace s index) : Granted s e := by
  unfold endpointTrace at listed
  rcases List.mem_append.mp listed with body | tail
  · rcases List.mem_append.mp body with start | child
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
      rcases start with rfl | rfl | rfl | rfl | rfl
      · exact event_grant entry 31
      · exact event_grant entry 32
      · exact event_grant entry 33
      · exact event_grant entry 34
      · exact event_grant entry 35
    · exact callee_grant entry inside true child
  · obtain rfl := List.mem_singleton.mp tail
    exact event_grant entry 36

private theorem probe_granted {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    {e : Access} (listed : e ∈ probeTrace s index) : Granted s e := by
  unfold probeTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · exact guard_granted entry inside head
  · split at tail
    · rcases List.mem_append.mp tail with node | ep
      · exact node_granted entry inside node
      · split at ep
        · exact endpoint_granted entry inside ep
        · contradiction
    · contradiction

private theorem scan_granted {s : State} (entry : Entry s) (index n : Nat) (bound : index + n ≤ slotCount)
    {e : Access} (listed : e ∈ scanTrace s index n) : Granted s e := by
  induction n generalizing index with
  | zero =>
    have h : e = event s.pc 42 := List.mem_singleton.mp listed
    subst e
    exact event_grant entry 42
  | succ n ih =>
    have inside : index < slotCount := by omega
    unfold scanTrace at listed
    rcases List.mem_append.mp listed with probe | after
    · exact probe_granted entry inside probe
    · split at after
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with rfl | rfl
        · exact event_grant entry 37
        · exact event_grant entry 38
      · rcases List.mem_append.mp after with next | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact event_grant entry 39
          · exact event_grant entry 40
          · exact event_grant entry 41
        · exact ih (index + 1) (by omega) tail

theorem trace_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ fullTrace s) : Granted s e := by
  unfold fullTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · rcases List.mem_append.mp head with prep | scan
    · exact prepare_granted entry prep
    · exact scan_granted entry 0 slotCount (by simp) scan
  · exact pop_granted entry tail

theorem Verified.memoryFrame {s t : State} (entry : Entry s) (verified : Verified s t) :
    (∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a := by
  refine ⟨?_, ?_⟩
  · intro a outside
    rw [verified.state.memory]
    exact stack_prefix_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) outside
  · intro a
    rw [verified.state.memory]
    exact writeBytes_perm _ _ _ _

end Discv5.RequestMatch.ARM64
