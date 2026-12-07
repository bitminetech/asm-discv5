import Proofs.Discv5OwnedKeyRISCV64Run

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine granulesAt)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

private theorem caller_fetch {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 48) (data : Address) : ∀ f ∈ (event base site data).granules,
      (f.2 = 2 ∨ f.2 = 4) ∧ ∀ i < f.2,
        InputCode base (f.1 + BitVec.ofNat 64 i) ∧ p.executable (f.1 + BitVec.ofNat 64 i) := by
  let off := (siteAt site).offset
  let pc := sitePC base site
  obtain ⟨_, within2, within4⟩ := geometry (site_mem site)
  change off + 2 ≤ 114 at within2
  have baseLimit := entry.callerValid
  change base.toNat + 116 ≤ 2^64 at baseLimit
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
        exact ⟨.inl rfl, body_span entry.callerValid (off := off) (width := 2) (by omega)⟩
      | base word =>
        rw [encoding] at hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl
        · exact ⟨.inl rfl, body_span entry.callerValid (off := off) (width := 2) (by omega)⟩
        · refine ⟨.inl rfl, ?_⟩
          have full := within4 (.inr (by rw [encoding]; rfl))
          have addr : pc + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
            change base + BitVec.ofNat 64 off + BitVec.ofNat 64 2 = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [addr]
          exact body_span entry.callerValid (by omega)
  exact ⟨hasSpan.1, fun i hi => ⟨.inl (hasSpan.2 i hi), entry.platform.execGrant _ (.inl (hasSpan.2 i hi))⟩⟩

private theorem pure_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 48) (noRead : (event base site).read = none) (noWrite : (event base site).write = none) :
    Granted p s base (event base site) :=
  ⟨caller_fetch entry site 0, fun _ _ h => by rw [noRead] at h; contradiction,
    fun _ _ h => by rw [noWrite] at h; contradiction⟩

private theorem read_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 48) (address : Address) (width : Nat) (code : (event base site address).read = some (address, width))
    (noWrite : (event base site address).write = none)
    (loan : ∀ i < width, InputData s base (address + BitVec.ofNat 64 i) ∨
      (stack s).Contains (address + BitVec.ofNat 64 i)) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, ?_, fun _ _ h => by rw [noWrite] at h; contradiction⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨loan i hi, entry.platform.readGrant _ (loan i hi)⟩

private theorem write_event {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (site : Fin 48) (address : Address) (width : Nat) (code : (event base site address).write = some (address, width))
    (noRead : (event base site address).read = none) (loan : Span (stack s) address width) :
    Granted p s base (event base site address) := by
  refine ⟨caller_fetch entry site address, fun _ _ h => by rw [noRead] at h; contradiction, ?_⟩
  intro a w access i hi
  rw [code] at access
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj access)
  exact ⟨loan i hi, entry.platform.writeGrant _ (loan i hi), entry.platform.normal _ (loan i hi)⟩

private theorem spills_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n : Nat) (fits : n ≤ 13) {e : Access} (member : e ∈ spillsTrace s base n fits) : Granted p s base e := by
  induction n with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 0 rfl rfl
  | succ n ih =>
    let i : Fin 48 := ⟨n + 1, by omega⟩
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
  unfold prepareTrace at member
  rcases List.mem_append.mp member with head | tail
  · exact spills_granted entry 13 (by decide) head
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl
    · exact pure_event entry 14 rfl rfl
    · exact pure_event entry 15 rfl rfl
    · exact pure_event entry 16 rfl rfl
    · exact pure_event entry 17 rfl rfl
    · exact pure_event entry 18 rfl rfl

private theorem restore_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ exitTrace s base) : Granted p s base e := by
  unfold exitTrace at member
  rcases List.mem_append.mp member with head | tail
  · unfold restoreTrace at head
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp head
    let i : Fin 48 := ⟨33 + n, by have := n.isLt; omega⟩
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
    · exact pure_event entry 46 rfl rfl
    · exact pure_event entry 47 rfl rfl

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
      · simp only [roundTrace, List.mem_cons, List.not_mem_nil, or_false] at head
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
    (i : Candidate) (length : keyLength s = BitVec.ofNat 64 (count i)) {e : Access}
    (member : e ∈ compareEvents base (key s) (nameAddress base i) (count i)) :
    Granted p s base e := by
  let l := key s
  let r := nameAddress base i
  obtain ⟨e, head, rfl⟩ := List.mem_map.mp member
  refine ⟨?_, ?_, fun _ _ h => by contradiction⟩
  · intro fetch accessed
    have h : e ∈ Discv5.Model.ByteEqual.RISCV64.callTrace (target base) l r (count i) := head
    obtain ⟨i, eq⟩ := child_site _ _ _ _ h
    change fetch ∈ e.fetches at accessed
    rw [eq] at accessed
    exact child_fetch entry i accessed
  · intro a w read k hi
    change e.data.map (fun v => (v, 1)) = some (a, w) at read
    obtain ⟨v, yes, eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have listed := List.mem_filterMap.mpr ⟨e, head, yes⟩
    rw [Discv5.Model.ByteEqual.RISCV64.callTrace_reads] at listed
    obtain ⟨j, indexOK, which⟩ := List.mem_flatMap.mp listed
    have jOK := List.mem_range.mp indexOK
    have h : k = 0 := by omega
    subst k
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have fits : InputData s base v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with eq | eq
      · have within : j < (input s).size := input_size length ▸ jOK
        exact .inl (eq.symm ▸ region_contains_offset _ entry.inputValid j within)
      · exact .inr (.inr (eq.symm ▸ name_point entry i j jOK))
    exact ⟨.inl fits, entry.platform.readGrant _ (.inl fits)⟩

private theorem metadata_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Candidate) (site : Fin 48) (k : Nat) (inside : k < 2)
    (rd : (event base site (rowAddress base i.val + BitVec.ofNat 64 k)).read =
      some (rowAddress base i.val + BitVec.ofNat 64 k, 1))
    (wr : (event base site (rowAddress base i.val + BitVec.ofNat 64 k)).write = none) :
    Granted p s base (event base site (rowAddress base i.val + BitVec.ofNat 64 k)) := by
  apply read_event entry site _ _ rd wr
  intro j h
  have zero : j = 0 := by omega
  subst j
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact .inl (.inr (.inl (metadata_point entry i k inside)))

private theorem probe_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Candidate) {e : Access} (member : e ∈ probeTrace s base i) : Granted p s base e := by
  unfold probeTrace at member
  rcases List.mem_append.mp member with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · exact metadata_granted entry i 19 1 (by decide) rfl rfl
    · exact pure_event entry 20 rfl rfl
  · split at tail
    next aligned =>
      rcases List.mem_append.mp tail with h | ret
      · rcases List.mem_append.mp h with args | child
        · rcases List.mem_append.mp args with args | call
          · simp only [argumentTrace, List.mem_cons, List.not_mem_nil, or_false] at args
            rcases args with rfl | rfl | rfl | rfl | rfl | rfl
            · exact metadata_granted entry i 21 0 (by decide) rfl rfl
            · exact pure_event entry 22 rfl rfl
            · exact pure_event entry 23 rfl rfl
            · exact pure_event entry 24 rfl rfl
            · exact pure_event entry 25 rfl rfl
            · exact pure_event entry 26 rfl rfl
          · obtain rfl := List.mem_singleton.mp call
            exact pure_event entry callSite rfl rfl
        · exact compare_granted entry i (beq_iff_eq.mp aligned) child
      · obtain rfl := List.mem_singleton.mp ret
        exact pure_event entry resumeSite rfl rfl
    next _ => contradiction

private theorem scan_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (index count : Nat) (bound : index + count ≤ 6)
    {e : Access} (member : e ∈ scanTrace p s base index count) : Granted p s base e := by
  induction count generalizing index with
  | zero =>
    obtain rfl := List.mem_singleton.mp member
    exact pure_event entry 32 rfl rfl
  | succ count ih =>
    have inside : index < 6 := by omega
    unfold scanTrace at member
    rcases List.mem_append.mp member with head | tail
    · exact probe_granted entry (candidate index) head
    · split at tail
      · contradiction
      · rcases List.mem_append.mp tail with next | later
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact pure_event entry 29 rfl rfl
          · exact pure_event entry 30 rfl rfl
          · exact pure_event entry 31 rfl rfl
        · exact ih (index + 1) (by omega) later

theorem trace_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {e : Access} (member : e ∈ fullTrace p s base) : Granted p s base e := by
  unfold fullTrace at member
  rcases List.mem_append.mp member with body | tail
  · rcases List.mem_append.mp body with begin | scan
    · exact prepare_granted entry begin
    · exact scan_granted entry 0 6 (by decide) scan
  · exact restore_granted entry tail

end Discv5.OwnedKey.RISCV64
