import Proofs.Discv5ChallengeFindARM64Run

namespace Discv5.ChallengeFind.ARM64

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
  exact Or.inl (offset_in entry.callerValid (by change 4 * site.val + i < 260; have := site.isLt; omega))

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
  exact ⟨stack_grant entry [] off 16 fit, fun i hi => .inl (stack_inside entry fit i hi)⟩

private theorem pop_grant {s : State} (entry : Entry s) (site : Site) (off : Nat)
    (fit : off + 16 ≤ 96) : Granted s (popEvent s site off) := by
  have fetch := caller_fetch entry site
  refine ⟨fetch.1, fetch.2, ?_, fun _ _ h => by contradiction⟩
  intro a w signature
  have eq : some ((stack s).base + BitVec.ofNat 64 off, 16) = some (a, w) := signature
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨?_, fun i inside => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stack_inside entry fit i inside)))))⟩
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

private theorem read_grant {s : State} (entry : Entry s) (site : Site) (address : Address)
    (canRead : s.mem.canRead address 8 = true)
    (span : ∀ i < 8, ReadRegion s (address + BitVec.ofNat 64 i)) :
    Granted s ⟨sitePC s.pc site, some (address, 8), none⟩ := by
  have fetch := caller_fetch entry site
  refine ⟨fetch.1, fetch.2, ?_, fun _ _ eq => by contradiction⟩
  intro a w same
  have addr : some (address, 8) = some (a, w) := same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj addr)
  exact ⟨canRead, span⟩

private theorem prepare_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ prepareTrace s) :
    Granted s e := by
  unfold prepareTrace scratchTrace contextTrace offsetTrace setupLoopTrace at listed
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with (((setup | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
  · exact setup_granted entry setup
  · exact event_grant entry 7
  · exact event_grant entry 8
  · exact event_grant entry 9
  · exact event_grant entry 10
  · exact read_grant entry 11 _ entry.clockRead (fun _ hi => .inr (.inr (.inr (.inr (.inr (offset_in (clock_valid entry) hi))))))
  · exact event_grant entry 12
  · exact read_grant entry 13 _ entry.contextRead (fun _ hi => .inl (offset_in (context_valid entry) hi))
  · exact event_grant entry 14
  · exact event_grant entry 15
  · exact event_grant entry 16
  · exact event_grant entry 17
  · exact event_grant entry 18
  · exact event_grant entry 19
  · exact event_grant entry 20

private theorem pop_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ finishTrace s) :
    Granted s e := by
  have h : finishTrace s =
      [popEvent s 58 80, popEvent s 59 64, popEvent s 60 48, popEvent s 61 32,
        popEvent s 62 16, popEvent s 63 0, event s.pc 64] := by
    unfold finishTrace popEvent event restoreTrace restoreEvent Discv5.Bucket.ARM64.slot
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  rw [h] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pop_grant entry 58 80 (by decide)
  · exact pop_grant entry 59 64 (by decide)
  · exact pop_grant entry 60 48 (by decide)
  · exact pop_grant entry 61 32 (by decide)
  · exact pop_grant entry 62 16 (by decide)
  · exact pop_grant entry 63 0 (by decide)
  · exact event_grant entry 64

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

private theorem sent_grant {s : State} (entry : Entry s) (site : Site) {i : Nat} (inside : i < slotCount) :
    Granted s (sentEvent s site i) :=
  read_grant entry site _ (entry.markerRead i inside)
    (fun _ hj => .inr (.inr (.inl (table_span entry inside (off := 64) (by decide) _ hj))))

private theorem clear_grant {s : State} (entry : Entry s) {i : Nat} (inside : i < slotCount) :
    Granted s (clearEvent s i) := by
  have fetch := caller_fetch entry 26
  refine ⟨fetch.1, fetch.2, fun _ _ eq => by contradiction, ?_⟩
  intro a w written
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj written)
  exact ⟨entry.markerWrite i inside, fun j hj => .inr ⟨i, inside, offset_in (sent_valid entry inside) hj⟩⟩

private theorem expiry_grant {s : State} (entry : Entry s) {i : Nat} (inside : i < slotCount)
    {e : Access} (listed : e ∈ expiryTrace s i) : Granted s e := by
  unfold expiryTrace at listed
  rcases List.mem_append.mp listed with first | rest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl
    · exact sent_grant entry 21 inside
    · exact event_grant entry 22
  · split at rest
    · contradiction
    · rcases List.mem_append.mp rest with time | expired
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at time
        rcases time with rfl | rfl | rfl
        · exact event_grant entry 23
        · exact event_grant entry 24
        · exact event_grant entry 25
      · split at expired
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at expired
          rcases expired with rfl | rfl
          · exact clear_grant entry inside
          · exact event_grant entry 27
        · contradiction

private theorem match_grant {s : State} (entry : Entry s) {index : Nat} (inside : index < slotCount)
    (live : usable s index = true) {e : Access} (listed : e ∈ matchTrace s index) : Granted s e := by
  have active : occupied s.mem (slotAddress (table s) index) = true := (Bool.and_eq_true_iff.mp live).1
  unfold matchTrace at listed
  rcases List.mem_append.mp listed with id | ep
  · unfold idTrace at id
    rcases List.mem_append.mp id with block | last
    · rcases List.mem_append.mp block with beforeCall | call
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at beforeCall
        rcases beforeCall with rfl | rfl | rfl | rfl
        · exact event_grant entry 28
        · exact event_grant entry 29
        · exact event_grant entry 30
        · exact event_grant entry 31
      · exact callee_grant entry inside active false call
    · obtain rfl := List.mem_singleton.mp last
      exact event_grant entry 32
  · split at ep
    · rcases List.mem_append.mp ep with compared | pick
      · unfold endpointTrace at compared
        rcases List.mem_append.mp compared with block | last
        · rcases List.mem_append.mp block with beforeCall | call
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at beforeCall
            rcases beforeCall with rfl | rfl | rfl | rfl
            · exact event_grant entry 33
            · exact event_grant entry 34
            · exact event_grant entry 35
            · exact event_grant entry 36
          · exact callee_grant entry inside active true call
        · obtain rfl := List.mem_singleton.mp last
          exact event_grant entry 37
      · split at pick
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at pick
          rcases pick with rfl | rfl
          · exact event_grant entry 38
          · exact event_grant entry 39
        · contradiction
    · contradiction

private theorem free_grant {s : State} (entry : Entry s) {spare : Spare}
    (prior : ∀ j, spare = some j → j.1 < slotCount) {e : Access}
    (listed : e ∈ freeTrace s spare) : Granted s e := by
  unfold freeTrace at listed
  rcases List.mem_append.mp listed with branch | rest
  · obtain rfl := List.mem_singleton.mp branch
    exact event_grant entry 48
  · cases spare with
    | none =>
      obtain rfl := List.mem_singleton.mp rest
      exact event_grant entry 51
    | some pair =>
      obtain ⟨j, old⟩ := pair
      rcases List.mem_append.mp rest with read | move
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at read
        rcases read with rfl | rfl
        · exact sent_grant entry 49 (prior _ rfl)
        · exact event_grant entry 50
      · split at move
        · contradiction
        · obtain rfl := List.mem_singleton.mp move
          exact event_grant entry 51

private theorem occupied_grant {s : State} (entry : Entry s) {i : Nat} (inside : i < slotCount) {spare : Spare}
    (prior : ∀ j, spare = some j → j.1 < slotCount) {e : Access}
    (listed : e ∈ occupiedTrace s i spare) : Granted s e := by
  unfold occupiedTrace at listed
  rcases List.mem_append.mp listed with branch | rest
  · obtain rfl := List.mem_singleton.mp branch
    exact event_grant entry 40
  · cases spare with
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl
      · exact event_grant entry 46
      · exact event_grant entry 47
    | some pair =>
      obtain ⟨j, old⟩ := pair
      rcases List.mem_append.mp rest with read | more
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at read
        rcases read with rfl | rfl
        · exact sent_grant entry 41 (prior _ rfl)
        · exact event_grant entry 42
      · split at more
        · contradiction
        · unfold rankingTrace at more
          rcases List.mem_append.mp more with compare | move
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at compare
            rcases compare with rfl | rfl | rfl
            · exact sent_grant entry 43 inside
            · exact event_grant entry 44
            · exact event_grant entry 45
          · split at move
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at move
              rcases move with rfl | rfl
              · exact event_grant entry 46
              · exact event_grant entry 47
            · contradiction

private theorem round_grant {s : State} (entry : Entry s) {i : Nat} (inside : i < slotCount) {spare : Spare}
    (prior : ∀ j, spare = some j → j.1 < slotCount) {e : Access}
    (listed : e ∈ roundTrace s i spare) : Granted s e := by
  unfold roundTrace at listed
  rcases List.mem_append.mp listed with age | rest
  · exact expiry_grant entry inside age
  · split at rest
    · rename_i live
      rcases List.mem_append.mp rest with compare | remember
      · exact match_grant entry inside live compare
      · split at remember
        · contradiction
        · exact occupied_grant entry inside prior remember
    · exact free_grant entry prior rest

private theorem remember_bound {spare : Spare} {i : Nat} {word : Address} (prior : ∀ j, spare = some j → j.1 < i) :
    ∀ pair, remember spare i word = some pair → pair.1 < i + 1 := by
  intro pair hit
  cases spare with
  | none =>
    obtain rfl := Option.some.inj hit
    omega
  | some prev =>
    obtain ⟨j, stamp⟩ := prev
    change (if word < stamp then some (i, word) else some (j, stamp)) = some pair at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      omega
    · exact Nat.lt_succ_of_lt (prior _ hit)

private theorem scan_granted {s : State} (entry : Entry s) (n index : Nat) (spare : Spare)
    (bound : index + n ≤ slotCount) (prior : ∀ j, spare = some j → j.1 < index)
    {e : Access} (listed : e ∈ scanTrace s n index spare) : Granted s e := by
  induction n generalizing index spare with
  | zero =>
    unfold scanTrace choiceTrace at listed
    rcases List.mem_append.mp listed with zero | use
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at zero
      rcases zero with rfl | rfl
      · exact event_grant entry 55
      · exact event_grant entry 56
    · split at use
      · contradiction
      · obtain rfl := List.mem_singleton.mp use
        exact event_grant entry 57
  | succ n ih =>
    have inside : index < slotCount := by omega
    unfold scanTrace at listed
    rcases List.mem_append.mp listed with current | after
    · exact round_grant entry inside (fun j hj => by have := prior j hj; omega) current
    · split at after
      · contradiction
      · rcases List.mem_append.mp after with next | tail
        · simp only [advanceTrace, List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact event_grant entry 52
          · exact event_grant entry 53
          · exact event_grant entry 54
        · exact ih _ _ (by omega) (remember_bound prior) tail

theorem trace_granted {s : State} (entry : Entry s) {e : Access} (listed : e ∈ fullTrace s) : Granted s e := by
  unfold fullTrace at listed
  rcases List.mem_append.mp listed with before | finish
  · rcases List.mem_append.mp before with prepare | body
    · exact prepare_granted entry prepare
    · exact scan_granted entry slotCount 0 none (by simp) (by simp) body
  · exact pop_granted entry finish

private theorem cleared_bound (s : State) (count i : Nat) (spare : Spare) (fit : i + count ≤ slotCount) :
    ∀ j ∈ (searchFrom s count i spare).cleared, j < slotCount := by
  induction count generalizing i spare with
  | zero => simp [searchFrom, search]
  | succ count ih =>
    rw [search_unroll]
    split
    · simp
    · intro j member
      rcases List.mem_append.mp member with now | rest
      · unfold clearedNow at now
        split at now
        · obtain rfl := List.mem_singleton.mp now
          omega
        · contradiction
      · exact ih _ _ (by omega) j rest

theorem Verified.memoryFrame {s t : State} (entry : Entry s) (verified : Verified s t) :
    (∀ a, ¬WriteRegion s a → t.mem.cells a = s.mem.cells a) ∧
    (∀ i < slotCount, t.mem.read64 (sentAddress s i) = resultingSent s i) ∧
    ∀ a, t.mem.perm a = s.mem.perm a := by
  let indices := (reference (slotData s) (request s) (endpointBytes s) (clock s) (any s)).cleared
  have valid := cleared_bound s slotCount 0 none (by simp)
  have frame : MemoryFrame s t.mem := ⟨indices, valid, verified.state.memory⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    have before := frame.cell entry (p := a) (fun i hi hit => outside (.inr ⟨i, hi, hit⟩))
    refine before.trans (stack_prefix_outside entry (bytes := savedBytes s 6) ?_ (fun hit => outside (.inl hit)))
    rw [saved_length]
    decide
  · intro i hi
    rw [verified.state.memory]
    exact cleared_read_sent entry hi indices valid
  · intro a
    obtain ⟨history, _, mem⟩ := frame.history
    rw [mem]
    have stable (xs : List Nat) (m : Memory) : (xs.foldl (clearSent s) m).perm a = m.perm a := by
      induction xs generalizing m with
      | nil => rfl
      | cons i tail ih =>
        change (tail.foldl (clearSent s) (clearSent s m i)).perm a = _
        rw [ih, clearSent, Discv5.Bucket.ARM64.write64_bytes, writeBytes_perm]
    exact (stable history _).trans (writeBytes_perm _ _ _ _)

end Discv5.ChallengeFind.ARM64
