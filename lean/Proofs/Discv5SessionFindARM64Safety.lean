import Proofs.Discv5SessionFindARM64Run

namespace Discv5.SessionFind.ARM64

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
  exact Or.inl (offset_in entry.callerValid (by change 4 * site.val + i < 168; have := site.isLt; omega))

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

private theorem context_grant {s : State} (entry : Entry s) :
    Granted s ⟨sitePC s.pc 10, some (context s, 8), none⟩ := by
  have fetch := caller_fetch entry 10
  refine ⟨fetch.1, fetch.2, ?_, fun _ _ eq => by contradiction⟩
  intro a w same
  have addr : some (context s, 8) = some (a, w) := same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj addr)
  exact ⟨entry.contextRead, fun i hi => Or.inl (offset_in (context_valid entry) hi)⟩

private theorem prepare_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ prepareTrace s) :
    Granted s e := by
  rcases List.mem_append.mp listed with head | tail
  · exact setup_granted entry head
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact event_grant entry 7
    · exact event_grant entry 8
    · exact event_grant entry 9
    · exact context_grant entry
    · exact event_grant entry 11
    · exact event_grant entry 12
    · exact event_grant entry 13
    · exact event_grant entry 14
    · exact event_grant entry 15
    · exact event_grant entry 16

private theorem pop_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ finishTrace s) :
    Granted s e := by
  have h : finishTrace s =
      [popEvent s 35 80, popEvent s 36 64, popEvent s 37 48, popEvent s 38 32,
        popEvent s 39 16, popEvent s 40 0, event s.pc 41] := by
    unfold finishTrace popEvent event restoreTrace restoreEvent Discv5.Bucket.ARM64.slot
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  rw [h] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pop_grant entry 35 80 (by decide)
  · exact pop_grant entry 36 64 (by decide)
  · exact pop_grant entry 37 48 (by decide)
  · exact pop_grant entry 38 32 (by decide)
  · exact pop_grant entry 39 16 (by decide)
  · exact pop_grant entry 40 0 (by decide)
  · exact event_grant entry 41

private def equalOffsets : List Nat :=
  [0] ++ (List.replicate 32 [4,8,12,16,20,24,28]).flatten ++ [4,32,36,40]

private theorem equal_fetch (base l r : Address) :
    (Discv5.Model.ByteEqual.ARM64.callTrace base l r 32).map Prod.fst =
      equalOffsets.map (fun i => base + BitVec.ofNat 64 i) := by
  simp only [Discv5.Model.ByteEqual.ARM64.callTrace, equalOffsets, List.cons_append, List.nil_append, List.map_cons,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem callee_grant {s : State} (entry : Entry s) {index : Nat} (within : index < slotCount)
    (active : occupied s.mem (slotAddress (table s) index) = true) (ep : Bool) {e : Access}
    (listed : e ∈ compareEvents s.pc (slotAddress (table s) index + fieldOffset ep) (peer s ep)) :
    Granted s e := by
  let p := slotAddress (table s) index + fieldOffset ep
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp listed
  have pcs : r.1 ∈ (Discv5.Model.ByteEqual.ARM64.callTrace (target s.pc) p (peer s ep) 32).map Prod.fst :=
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
        (Discv5.Model.ByteEqual.ARM64.callTrace (target s.pc) p (peer s ep) 32).filterMap Prod.snd :=
      List.mem_filterMap.mpr ⟨r, inside, addrEq⟩
    obtain ⟨j, hj, yes | yes⟩ := (Discv5.Model.ByteEqual.ARM64.callTrace_read_footprint _ _ _ _ 32).mp hit
    · subst address
      have inside : ∀ i < 1, ReadRegion s (p + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := by
        intro i hi
        have : i = 0 := by omega
        subst i
        rw [BitVec.add_zero]
        cases ep
        · exact .inr (.inr (.inl (table_span entry within (off := 0) (w := 32) (by decide) j hj)))
        · exact .inr (.inr (.inl (table_span entry within (off := 32) (w := 32) (by decide) j hj)))
      refine ⟨?_, inside⟩
      cases ep
      · exact entry.identifierRead index within active j hj
      · exact entry.recordEndpointRead index within active j hj
    · subst address
      have inside : ∀ i < 1, ReadRegion s (peer s ep + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := by
        intro i hi
        have : i = 0 := by omega
        subst i
        rw [BitVec.add_zero]
        cases ep
        · exact .inr (.inl (offset_in entry.needleValid hj))
        · exact .inr (.inr (.inr (.inl (offset_in entry.endpointValid hj))))
      refine ⟨?_, inside⟩
      cases ep
      · exact entry.needleRead j hj
      · exact entry.endpointRead j hj

private theorem marker_grant {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount) :
    Granted s ⟨sitePC s.pc 17, some (slotAddress (table s) index + 64#64, 8), none⟩ := by
  have fetch := caller_fetch entry 17
  refine ⟨fetch.1, fetch.2, ?_, fun _ _ eq => by contradiction⟩
  intro a w signature
  have eq : some (slotAddress (table s) index + 64#64, 8) = some (a, w) := signature
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨entry.markerRead index inside,
    fun i hi => Or.inr (Or.inr (Or.inl (table_span entry inside (off := 64) (by decide) i hi)))⟩

private theorem probe_granted {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    {e : Access} (listed : e ∈ probeTrace s index) : Granted s e := by
  unfold probeTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · exact marker_grant entry inside
    · exact event_grant entry 18
  · split at tail
    next active =>
      rcases List.mem_append.mp tail with id | ep
      · unfold idTrace at id
        rcases List.mem_append.mp id with block | last
        · rcases List.mem_append.mp block with beforeCall | call
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at beforeCall
            rcases beforeCall with rfl | rfl | rfl | rfl
            · exact event_grant entry 19
            · exact event_grant entry 20
            · exact event_grant entry 21
            · exact event_grant entry 22
          · exact callee_grant entry inside active false call
        · cases List.mem_singleton.mp last
          exact event_grant entry 23
      · split at ep
        · unfold endpointTrace at ep
          rcases List.mem_append.mp ep with block | last
          · rcases List.mem_append.mp block with beforeCall | call
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at beforeCall
              rcases beforeCall with rfl | rfl | rfl | rfl
              · exact event_grant entry 24
              · exact event_grant entry 25
              · exact event_grant entry 26
              · exact event_grant entry 27
            · exact callee_grant entry inside active true call
          · cases List.mem_singleton.mp last
            exact event_grant entry 28
        · contradiction
    next => contradiction

private theorem scan_granted {s : State} (entry : Entry s) (index n : Nat) (bound : index + n ≤ slotCount)
    {e : Access} (listed : e ∈ scanTrace s index n) : Granted s e := by
  induction n generalizing index with
  | zero =>
    have h : e = event s.pc 34 := List.mem_singleton.mp listed
    subst e
    exact event_grant entry 34
  | succ n ih =>
    have inside : index < slotCount := by omega
    unfold scanTrace at listed
    rcases List.mem_append.mp listed with probe | after
    · exact probe_granted entry inside probe
    · split at after
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with rfl | rfl
        · exact event_grant entry 29
        · exact event_grant entry 30
      · rcases List.mem_append.mp after with next | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact event_grant entry 31
          · exact event_grant entry 32
          · exact event_grant entry 33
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

end Discv5.SessionFind.ARM64
