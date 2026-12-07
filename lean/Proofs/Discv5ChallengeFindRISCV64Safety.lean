import Proofs.Discv5ChallengeFindRISCV64Run

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine granulesAt)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

private theorem caller_fetch {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 76) (data : Address) : ∀ f ∈ (event base site data).granules,
      (f.2 = 2 ∨ f.2 = 4) ∧ ∀ i < f.2,
        InputCode base (f.1 + BitVec.ofNat 64 i) ∧ p.executable (f.1 + BitVec.ofNat 64 i) := by
  let off := (siteAt site).offset
  let pc := sitePC base site
  obtain ⟨_, within2, within4⟩ := geometry (site_mem site)
  change off + 2 ≤ 206 at within2
  have baseLimit := entry.callerValid
  change base.toNat + 208 ≤ 2^64 at baseLimit
  have align := entry.alignment
  have pcNat : pc.toNat = base.toNat + off := by
    have small : off < 2^64 := by omega
    have sum : base.toNat + off < 2^64 := by omega
    change (base + BitVec.ofNat 64 off).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  intro f hit
  change f ∈ granulesAt pc (siteAt site).encoding at hit
  have hasSpan : (f.2 = 2 ∨ f.2 = 4) ∧ Span (callerCode base) f.1 f.2 := by
    unfold granulesAt at hit
    split at hit
    next aligned =>
      have h : pc.toNat % 4 = 0 := by
        rw [word_aligned_of_toNat] at aligned
        exact of_decide_eq_true aligned
      have o : off % 4 = 0 := by omega
      obtain rfl := List.mem_singleton.mp hit
      exact ⟨.inr rfl, body_span entry.callerValid (within4 (.inl o))⟩
    next _ =>
      cases encoding : (siteAt site).encoding with
      | compressed half =>
        rw [encoding] at hit
        obtain rfl := List.mem_singleton.mp hit
        exact ⟨.inl rfl, body_span entry.callerValid (by change off + 2 ≤ 208; omega)⟩
      | base word =>
        rw [encoding] at hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact ⟨.inl rfl, body_span entry.callerValid (by change off + 2 ≤ 208; omega)⟩
        · refine ⟨.inl rfl, ?_⟩
          have full := within4 (.inr (by rw [encoding]; rfl))
          have addr : pc + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
            change base + BitVec.ofNat 64 off + BitVec.ofNat 64 2 = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [addr]
          exact body_span entry.callerValid (by omega)
  exact ⟨hasSpan.1, fun i hi => ⟨.inl (hasSpan.2 i hi), entry.platform.execGrant _ (.inl (hasSpan.2 i hi))⟩⟩

private theorem pure_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 76) (noRead : (event base site).read = none) (noWrite : (event base site).write = none) :
    Granted p s base (event base site) :=
  ⟨caller_fetch entry site 0, fun _ _ h => by rw [noRead] at h; contradiction,
    fun _ _ h => by rw [noWrite] at h; contradiction⟩

private theorem read_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 76) (address : Address) (width : Nat) (code : (event base site address).read = some (address, width))
    (noWrite : (event base site address).write = none)
    (loan : ∀ i < width, InputData p s (address + BitVec.ofNat 64 i) ∨
      (stack s).Contains (address + BitVec.ofNat 64 i)) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, ?_, fun _ _ h => by rw [noWrite] at h; contradiction⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨loan i hi, entry.platform.readGrant _ (loan i hi)⟩

private theorem write_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 76) (address : Address) (width : Nat) (code : (event base site address).write = some (address, width))
    (noRead : (event base site address).read = none) (loan : Span (stack s) address width) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, fun _ _ h => by rw [noRead] at h; contradiction, ?_⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨.inl (loan i hi), entry.platform.writeGrant _ (loan i hi), entry.platform.normal _ (loan i hi)⟩

private theorem spills_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 13) {e : Access} (member : e ∈ spillsTrace s base n fits) : Granted p s base e := by
  induction n with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 0 rfl rfl
  | succ n ih =>
    let i : Fin 76 := ⟨n + 1, by omega⟩
    change e ∈ spillsTrace s base n _ ++ [event base i (spillSlot s n)] at member
    rcases List.mem_append.mp member with head | tail
    · exact ih (by omega) head
    · obtain rfl := List.mem_singleton.mp tail
      have inst := (spill_opcode n (by omega) i rfl).2.2
      apply write_event entry i _ 8
      · simp only [event, observe, inst] <;> rfl
      · simp only [event, observe, inst] <;> rfl
      · exact (spill_slot entry n (by omega)).1

private theorem prepare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ prepareTrace s base) : Granted p s base e := by
  simp only [prepareTrace, inputTrace, clockTrace, seedTrace, List.append_assoc, List.cons_append, List.nil_append] at member
  rcases List.mem_append.mp member with head | tail
  · exact spills_granted entry 13 (by decide) head
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pure_event entry 14 rfl rfl
    · exact pure_event entry 15 rfl rfl
    · exact pure_event entry 16 rfl rfl
    · exact pure_event entry 17 rfl rfl
    · exact read_event entry 18 _ 8 rfl rfl (fun i hi => .inl (.inl (.inr (clock_span entry i hi))))
    · exact pure_event entry 19 rfl rfl
    · exact read_event entry 20 _ 8 rfl rfl (fun i hi => .inl (.inl (.inl (context_span entry i hi))))
    · exact pure_event entry 21 rfl rfl
    · exact pure_event entry 22 rfl rfl
    · exact pure_event entry 23 rfl rfl
    · exact pure_event entry 24 rfl rfl
    · exact pure_event entry 25 rfl rfl

private theorem restore_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ exitTrace s base) : Granted p s base e := by
  unfold exitTrace at member
  rcases List.mem_append.mp member with head | tail
  · unfold restoreTrace at head
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp head
    let i : Fin 76 := ⟨61 + n, by have := n.isLt; omega⟩
    have ⟨atOffset, _, inst⟩ := restore_opcode n.val n.isLt i rfl
    have pc : restorePC base n = sitePC base i := by unfold restorePC sitePC; rw [atOffset]
    change Granted p s base (observe (restorePC base n) (siteAt i) (spillSlot s n))
    rw [pc]
    apply read_event entry i _ 8
    · simp only [event, observe, inst] <;> rfl
    · simp only [event, observe, inst] <;> rfl
    · exact fun i hi => .inr ((spill_slot entry n n.isLt).1 i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact pure_event entry 74 rfl rfl
    · exact pure_event entry 75 rfl rfl

private theorem child_site (base a b : Address) (n : Nat) {e : Discv5.Model.ByteEqual.RISCV64.Observation}
    (member : e ∈ Discv5.Model.ByteEqual.RISCV64.callTrace base a b n) :
    ∃ i : Fin 12, e.fetches =
      Discv5.Model.ByteEqual.RISCV64.granulesAt (Discv5.Model.ByteEqual.RISCV64.sitePC base i)
        (Discv5.Model.ByteEqual.RISCV64.siteAt i).encoding := by
  open Discv5.Model.ByteEqual.RISCV64 in
  have loop (n : Nat) (a b : Address) (listed : e ∈ loopTrace base a b n) :
      ∃ i : Fin 12, e.fetches = Discv5.Model.ByteEqual.RISCV64.granulesAt
        (Discv5.Model.ByteEqual.RISCV64.sitePC base i) (Discv5.Model.ByteEqual.RISCV64.siteAt i).encoding := by
    induction n generalizing a b with
    | zero =>
      simp only [loopTrace, returnTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨10, rfl⟩
      · exact ⟨11, rfl⟩
    | succ n ih =>
      unfold loopTrace at listed
      rcases List.mem_append.mp listed with head | tail
      · simp only [Discv5.Model.ByteEqual.RISCV64.roundTrace, List.mem_cons, List.not_mem_nil, or_false] at head
        rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
      · exact ih _ _ tail
  rcases List.mem_cons.mp member with head | tail
  · subst e
    exact ⟨0, rfl⟩
  · exact loop n a b tail

private theorem child_fetch {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Fin 12) {f : Address × Nat}
    (listed : f ∈ Discv5.Model.ByteEqual.RISCV64.granulesAt
      (Discv5.Model.ByteEqual.RISCV64.sitePC (target base) i) (Discv5.Model.ByteEqual.RISCV64.siteAt i).encoding) :
    (f.2 = 2 ∨ f.2 = 4) ∧ ∀ k < f.2,
      InputCode base (f.1 + BitVec.ofNat 64 k) ∧ p.executable (f.1 + BitVec.ofNat 64 k) := by
  let site := Discv5.Model.ByteEqual.RISCV64.siteAt i
  have h : site ∈ Discv5.Model.ByteEqual.RISCV64.sites := List.getElem_mem i.isLt
  have fits := (Discv5.Model.ByteEqual.RISCV64.site_bounds h).1
  have contains : (f.2 = 2 ∨ f.2 = 4) ∧ Span (calleeCode base) f.1 f.2 := by
    unfold Discv5.Model.ByteEqual.RISCV64.granulesAt at listed
    split at listed
    · obtain rfl := List.mem_singleton.mp listed
      exact ⟨.inr rfl, Discv5.Model.ByteEqual.RISCV64.code_span _ entry.calleeValid _ _ fits⟩
    · change f ∈ (match site.encoding with
        | .compressed _ => [((target base) + BitVec.ofNat 64 site.offset, 2)]
        | .base _ => [((target base) + BitVec.ofNat 64 site.offset, 2),
            ((target base) + BitVec.ofNat 64 site.offset + 2#64, 2)]) at listed
      cases eq : site.encoding
      · rw [eq] at listed
        obtain rfl := List.mem_singleton.mp listed
        exact ⟨.inl rfl, Discv5.Model.ByteEqual.RISCV64.code_span _ entry.calleeValid _ _ (by omega)⟩
      · rw [eq] at listed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl
        · exact ⟨.inl rfl, Discv5.Model.ByteEqual.RISCV64.code_span _ entry.calleeValid _ _ (by omega)⟩
        · refine ⟨.inl rfl, ?_⟩
          change Span (calleeCode base) (target base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
          rw [Discv5.Model.ByteEqual.RISCV64.address_offset]
          exact Discv5.Model.ByteEqual.RISCV64.code_span _ entry.calleeValid _ _ (by omega)
  exact ⟨contains.1, fun k hk => ⟨.inr (contains.2 k hk), entry.platform.execGrant _ (.inr (contains.2 k hk))⟩⟩

private theorem compare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index : Nat} (inside : index < slotCount) (ep : Bool) {e : Access}
    (member : e ∈ compareEvents base (slotAddress (table p s) index + fieldOffset ep) (peer s ep)) :
    Granted p s base e := by
  let l := slotAddress (table p s) index + fieldOffset ep
  let r := peer s ep
  obtain ⟨e, head, rfl⟩ := List.mem_map.mp member
  refine ⟨?_, ?_, fun _ _ h => by contradiction⟩
  · intro fetch accessed
    have h : e ∈ Discv5.Model.ByteEqual.RISCV64.callTrace (target base) l r 32 := head
    obtain ⟨i, eq⟩ := child_site _ _ _ _ h
    change fetch ∈ e.fetches at accessed
    rw [eq] at accessed
    exact child_fetch entry i accessed
  · intro a w read i hi
    change e.data.map (fun v => (v, 1)) = some (a, w) at read
    obtain ⟨v, yes, eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have listed := List.mem_filterMap.mpr ⟨e, head, yes⟩
    rw [Discv5.Model.ByteEqual.RISCV64.callTrace_reads] at listed
    obtain ⟨j, indexOK, which⟩ := List.mem_flatMap.mp listed
    have jOK := List.mem_range.mp indexOK
    have h : i = 0 := by omega
    subst i
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have fits : DataBytes p s v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with eq | eq
      · exact .inl (eq.symm ▸ field_bytes entry inside ep jOK)
      · exact eq.symm ▸ input_bytes entry ep jOK
    exact ⟨.inl (.inr fits), entry.platform.readGrant _ (.inl (.inr fits))⟩

private theorem field_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index : Nat} (within : index < slotCount) (ep : Bool) {e : Access}
    (member : e ∈ probeFieldTrace p s base index ep) : Granted p s base e := by
  unfold probeFieldTrace at member
  rcases List.mem_append.mp member with before | last
  · rcases List.mem_append.mp before with args | called
    · cases ep <;> simp only [Bool.false_eq_true, if_false, Bool.true_eq, if_true,
        List.mem_cons, List.not_mem_nil, or_false] at args
      · rcases args with rfl | rfl | rfl
        · exact pure_event entry 32 rfl rfl
        · exact pure_event entry 33 rfl rfl
        · exact pure_event entry 34 rfl rfl
      · rcases args with rfl | rfl | rfl
        · exact pure_event entry 37 rfl rfl
        · exact pure_event entry 38 rfl rfl
        · exact pure_event entry 39 rfl rfl
    · rcases List.mem_cons.mp called with rfl | child
      · cases ep
        · exact pure_event entry 35 rfl rfl
        · exact pure_event entry 40 rfl rfl
      · exact compare_granted entry within ep child
  · obtain rfl := List.mem_singleton.mp last
    cases ep
    · exact pure_event entry 36 rfl rfl
    · exact pure_event entry 41 rfl rfl

private theorem sent_read_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (inside : i < slotCount) (site : Fin 76)
    (reading : (sentEvent p s base site i).read = some (sentAddress p s i, 8))
    (noWrite : (sentEvent p s base site i).write = none) : Granted p s base (sentEvent p s base site i) :=
  read_event entry site _ 8 reading noWrite (fun j fit =>
    .inl (.inr (.inl (table_span entry inside (off := 64) (by decide) j fit))))

private theorem sent_clear_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (inside : i < slotCount) : Granted p s base (sentEvent p s base 30 i) := by
  refine ⟨caller_fetch entry 30 _, fun _ _ h => by contradiction, ?_⟩
  intro a w write j fit
  change some (sentAddress p s i, 8) = some (a,w) at write
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj write)
  have member := Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ (sent_valid entry inside) j fit
  exact ⟨.inr ⟨i, inside, member⟩, entry.platform.sentGrant i inside _ member⟩

private theorem expiry_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (inside : i < slotCount) {e : Access} (member : e ∈ expiryTrace p s base i) :
    Granted p s base e := by
  unfold expiryTrace at member
  rcases List.mem_append.mp member with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · exact sent_read_granted entry inside 26 rfl rfl
    · exact pure_event entry 27 rfl rfl
  · split at tail
    · contradiction
    · rcases List.mem_append.mp tail with compare | clear
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at compare
        rcases compare with rfl | rfl
        · exact pure_event entry 28 rfl rfl
        · exact pure_event entry 29 rfl rfl
      · split at clear
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at clear
          rcases clear with rfl | rfl
          · exact sent_clear_granted entry inside
          · exact pure_event entry 31 rfl rfl
        · contradiction

private theorem match_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (inside : i < slotCount) {e : Access} (member : e ∈ matchTrace p s base i) : Granted p s base e := by
  unfold matchTrace at member
  rcases List.mem_append.mp member with id | tail
  · exact field_granted entry inside false id
  · split at tail
    · rcases List.mem_append.mp tail with endpoint | done
      · exact field_granted entry inside true endpoint
      · split at done
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at done
          rcases done with rfl | rfl
          · exact pure_event entry 42 rfl rfl
          · exact pure_event entry 43 rfl rfl
        · contradiction
    · contradiction

private theorem spare_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (inside : i < slotCount) (spare : Spare) (known : ∀ pair, spare = some pair → pair.1 < i)
    {e : Access} (member : e ∈ freeTrace p s base spare ∨ e ∈ occupiedTrace p s base i spare) :
    Granted p s base e := by
  cases spare with
  | none =>
    simp only [freeTrace, occupiedTrace, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl) | (rfl | rfl | rfl)
    · exact pure_event entry 51 rfl rfl
    · exact pure_event entry 54 rfl rfl
    · exact pure_event entry 44 rfl rfl
    · exact pure_event entry 49 rfl rfl
    · exact pure_event entry 50 rfl rfl
  | some pair =>
    obtain ⟨j, old⟩ := pair
    have prev := Nat.lt_trans (known (j,old) rfl) inside
    rcases member with free | used
    · simp only [freeTrace, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at free
      rcases free with rfl | rfl | rfl | tail
      · exact pure_event entry 51 rfl rfl
      · exact sent_read_granted entry prev 52 rfl rfl
      · exact pure_event entry 53 rfl rfl
      · split at tail
        · contradiction
        · obtain rfl := List.mem_singleton.mp tail
          exact pure_event entry 54 rfl rfl
    · simp only [occupiedTrace, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at used
      rcases used with rfl | rfl | rfl | tail
      · exact pure_event entry 44 rfl rfl
      · exact sent_read_granted entry prev 45 rfl rfl
      · exact pure_event entry 46 rfl rfl
      · split at tail
        · contradiction
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at tail
          rcases tail with rfl | rfl | last
          · exact sent_read_granted entry inside 47 rfl rfl
          · exact pure_event entry 48 rfl rfl
          · split at last
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
              rcases last with rfl | rfl
              · exact pure_event entry 49 rfl rfl
              · exact pure_event entry 50 rfl rfl
            · contradiction

private theorem scan_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (count i : Nat) (valid : i + count ≤ slotCount) (spare : Spare)
    (known : ∀ pair, spare = some pair → pair.1 < i)
    {e : Access} (member : e ∈ scanTrace p s base count i spare) : Granted p s base e := by
  induction count generalizing i spare with
  | zero =>
    simp only [scanTrace, choiceTrace, List.cons_append, List.nil_append, List.mem_cons] at member
    rcases member with rfl | rfl | tail
    · exact pure_event entry 58 rfl rfl
    · exact pure_event entry 59 rfl rfl
    · split at tail
      · contradiction
      · obtain rfl := List.mem_singleton.mp tail
        exact pure_event entry 60 rfl rfl
  | succ count ih =>
    have inside : i < slotCount := by omega
    unfold scanTrace at member
    rcases List.mem_append.mp member with head | tail
    · unfold roundTrace at head
      rcases List.mem_append.mp head with age | probe
      · exact expiry_granted entry inside age
      · split at probe
        · rcases List.mem_append.mp probe with matchEvents | spareEvents
          · exact match_granted entry inside matchEvents
          · split at spareEvents
            · contradiction
            · exact spare_granted entry inside spare known (.inr spareEvents)
        · exact spare_granted entry inside spare known (.inl probe)
    · split at tail
      · contradiction
      · rcases List.mem_append.mp tail with next | rest
        · simp only [advanceTrace, List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact pure_event entry 55 rfl rfl
          · exact pure_event entry 56 rfl rfl
          · exact pure_event entry 57 rfl rfl
        · apply ih (i+1) (by omega) _ ?_ rest
          intro pair equal
          cases spare with
          | none => exact Option.some.inj equal ▸ Nat.lt_succ_self i
          | some saved =>
            obtain ⟨j, old⟩ := saved
            by_cases lower : currentSent p s i < old
            · rw [remember, if_pos lower] at equal
              exact Option.some.inj equal ▸ Nat.lt_succ_self i
            · rw [remember, if_neg lower] at equal
              exact Nat.lt_succ_of_lt (known pair equal)

theorem trace_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ fullTrace p s base) : Granted p s base e := by
  unfold fullTrace at member
  rcases List.mem_append.mp member with body | tail
  · rcases List.mem_append.mp body with begin | scan
    · exact prepare_granted entry begin
    · exact scan_granted entry slotCount 0 (by decide) none (by simp) scan
  · exact restore_granted entry tail

end Discv5.ChallengeFind.RISCV64
