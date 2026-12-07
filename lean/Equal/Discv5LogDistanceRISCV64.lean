import Requirements.Discv5LogDistanceRISCV64
import Proofs.Discv5LogDistanceRISCV64Replay

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem in_region {region : Region} (valid : region.Valid) (i : Nat) (hi : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem observed_granules_in_code {base : Address} {site : Site}
    (valid : (textRegion base).Valid) (present : site ∈ sites) (aligned : base.toNat % 4 = 0)
    {g : Address × Nat}
    (hg : g ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) :
    Span (textRegion base) g.1 g.2 := by
  obtain ⟨_, _, within4⟩ := site_geometry present
  have within2 : site.offset + 2 ≤ 64 := by omega
  have valid' := valid
  change base.toNat + 64 ≤ 2 ^ 64 at valid'
  have pcNat : (base + BitVec.ofNat 64 site.offset).toNat = base.toNat + site.offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2 ^ 64 by omega)]
  have wordAlignment : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 site.offset)) 4 =
      decide (site.offset % 4 = 0) := by
    rw [word_aligned_of_toNat, pcNat]
    have modulo : (base.toNat + site.offset) % 4 = site.offset % 4 := by omega
    rw [modulo]
  simp only [granulesAt, wordAlignment, decide_eq_true_eq] at hg
  by_cases isWord : site.offset % 4 = 0
  · rw [if_pos isWord] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact address_span valid within4
  · rw [if_neg isWord] at hg
    cases shape : site.encoding with
    | compressed _ =>
      rw [shape] at hg
      obtain rfl := List.mem_singleton.mp hg
      exact address_span valid within2
    | base word =>
      rw [shape] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact address_span valid within2
      · have upper : base + BitVec.ofNat 64 site.offset + 2#64 =
            base + BitVec.ofNat 64 (site.offset + 2) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        change Span (textRegion base) (base + BitVec.ofNat 64 site.offset + 2#64) 2
        rw [upper]
        exact address_span valid within4

private theorem site_injective {first second : Site} (a : first ∈ sites) (b : second ∈ sites)
    (sameOffset : first.offset = second.offset) : first = second := by
  have unique : (sites.map Site.offset).Nodup := by decide +kernel
  have pairwise := List.pairwise_map.mp unique
  exact injective pairwise a b sameOffset
where
  injective {xs : List Site} {x y : Site}
      (unique : xs.Pairwise (fun p q => p.offset ≠ q.offset))
      (first : x ∈ xs) (second : y ∈ xs) (same : x.offset = y.offset) : x = y := by
    induction xs with
    | nil => contradiction
    | cons hd tl ih =>
      obtain ⟨front, rest⟩ := List.pairwise_cons.mp unique
      rcases List.mem_cons.mp first with rfl | xmem <;> rcases List.mem_cons.mp second with rfl | ymem
      · rfl
      · exact False.elim (front _ ymem same)
      · exact False.elim (front _ xmem same.symm)
      · exact ih rest xmem ymem

private theorem equal_fetch_sites {base : Address} {s : Machine} {a b : Site}
    (aSite : a ∈ sites) (bSite : b ∈ sites)
    (pcA : s.regs.get? .PC = some (base + BitVec.ofNat 64 a.offset))
    (pcB : s.regs.get? .PC = some (base + BitVec.ofNat 64 b.offset)) : a = b := by
  have pc := Option.some.inj (pcA.symm.trans pcB)
  have shifted := congrArg (· - base) pc
  change base + BitVec.ofNat 64 a.offset - base = base + BitVec.ofNat 64 b.offset - base at shifted
  rw [BitVec.add_comm base (BitVec.ofNat 64 a.offset), BitVec.add_sub_cancel,
    BitVec.add_comm base (BitVec.ofNat 64 b.offset), BitVec.add_sub_cancel] at shifted
  have n := congrArg BitVec.toNat shifted
  obtain ⟨_, _, aWidth⟩ := site_geometry aSite
  obtain ⟨_, _, bWidth⟩ := site_geometry bSite
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.offset < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.offset < 2 ^ 64 by omega)] at n
  exact site_injective aSite bSite n

private theorem replay_until_unique {base stop : Address} {s a b : Machine} {xs ys : List Access}
    (first : Retires base s xs a) (second : Retires base s ys b)
    (leftReturned : a.regs.get? .PC = some stop) (rightReturned : b.regs.get? .PC = some stop)
    (leftInside : ∀ event ∈ xs, event.pc ≠ stop) (rightInside : ∀ event ∈ ys, event.pc ≠ stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ atPC _ _ _ _ _ =>
      exact False.elim (rightInside _ List.mem_cons_self (Option.some.inj (atPC.symm.trans leftReturned)))
  | next site valid pc fetched decoded retired preserves rest ih =>
    cases second with
    | done =>
      exact False.elim (leftInside _ List.mem_cons_self (Option.some.inj (pc.symm.trans rightReturned)))
    | next other otherValid otherPC _ _ otherRetired _ otherRest =>
      cases equal_fetch_sites valid otherValid pc otherPC
      have states : _ := EStateM.Result.ok.inj (retired.symm.trans otherRetired)
      cases states.2
      obtain ⟨rfl, rfl⟩ := ih otherRest leftReturned rightReturned
        (fun a ha => leftInside a (List.mem_cons_of_mem _ ha))
        (fun a ha => rightInside a (List.mem_cons_of_mem _ ha))
      exact ⟨rfl, rfl⟩

private theorem complete_unique {base : Address} {s a b : Machine} {xs ys : List Access}
    (ha : Completed base s a xs) (hb : Completed base s b ys) : a = b ∧ xs = ys :=
  replay_until_unique ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2


private theorem event_granted {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) (index : Fin 20) (data : Address)
    (load : ∀ addr, (event base index data).data = some addr →
      ((byteLoan (pointer s)).Contains addr ∨ (byteLoan (rightPointer s)).Contains addr) ∧
        mapping.readable addr) : Granted mapping base s (event base index data) := by
  have site := site_member index
  have inside := (site_geometry site).2.2
  refine ⟨?_, ?_, load⟩
  · exact in_region (region := textRegion base) entry.codeExtent (siteAt index).offset (by change _ < 64; omega)
  · intro granule present j small
    have valid := observed_granules_in_code entry.codeExtent site entry.codeAlignment present j small
    exact ⟨valid, entry.platform.execGrant _ valid⟩

private theorem plain_event {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) (index : Fin 20) (nonLoad : (event base index).data = none) :
    Granted mapping base s (event base index) :=
  event_granted entry index 0 (by intro addr h; rw [nonLoad] at h; contradiction)

private theorem left_event {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) (i : Nat) (small : i < 32) :
    Granted mapping base s (event base 2 (pointer s + BitVec.ofNat 64 i)) := by
  apply event_granted entry 2
  intro addr h
  change some (pointer s + BitVec.ofNat 64 i) = some addr at h
  cases Option.some.inj h
  have loan := in_region (region := byteLoan (pointer s)) entry.leftExtent i small
  exact ⟨.inl loan, entry.platform.readGrant _ loan⟩

private theorem right_event {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) (i : Nat) (small : i < 32) :
    Granted mapping base s (event base 4 (rightPointer s + BitVec.ofNat 64 i)) := by
  apply event_granted entry 4
  intro addr h
  change some (rightPointer s + BitVec.ofNat 64 i) = some addr at h
  cases Option.some.inj h
  have loan := in_region (region := byteLoan (rightPointer s)) entry.rightExtent i small
  exact ⟨.inr loan, entry.rightPlatform.readGrant _ loan⟩

private theorem hit_granted {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) {count : Nat} {x : Access} (mem : x ∈ hitTrace base count) :
    Granted mapping base s x := by
  rw [hitTrace, List.mem_append, List.mem_append] at mem
  rcases mem with (start | shifts) | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
    rcases start with rfl | rfl | rfl
    · exact plain_event entry 12 rfl
    · exact plain_event entry 13 rfl
    · exact plain_event entry 14 rfl
  · obtain ⟨rep, many, eventMem⟩ := List.mem_flatten.mp shifts
    rw [List.eq_of_mem_replicate many] at eventMem
    simp only [shiftTrace, List.mem_cons, List.not_mem_nil, or_false] at eventMem
    rcases eventMem with rfl | rfl | rfl
    · exact plain_event entry 15 rfl
    · exact plain_event entry 16 rfl
    · exact plain_event entry 17 rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact plain_event entry 18 rfl
    · exact plain_event entry 19 rfl

private theorem loop_granted {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) {i n : Nat} (bound : i + n ≤ 32) {ev : Access}
    (mem : ev ∈ loopTrace base (pointer s) (rightPointer s)
      (differingByte mapping (pointer s) (rightPointer s)) i n) :
    Granted mapping base s ev := by
  induction n generalizing i with
  | zero =>
    simp only [loopTrace, zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact plain_event entry 10 rfl
    · exact plain_event entry 11 rfl
  | succ n ih =>
    rw [loopTrace, List.mem_append] at mem
    rcases mem with inScan | rest
    · simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at inScan
      rcases inScan with rfl | rfl | rfl | rfl | rfl | rfl
      · exact plain_event entry 1 rfl
      · exact left_event entry i (by omega)
      · exact plain_event entry 3 rfl
      · exact right_event entry i (by omega)
      · exact plain_event entry 5 rfl
      · exact plain_event entry 6 rfl
    · split at rest
      · rcases List.mem_append.mp rest with missed | tail
        · simp only [missTrace, List.mem_cons, List.not_mem_nil, or_false] at missed
          rcases missed with rfl | rfl | rfl
          · exact plain_event entry 7 rfl
          · exact plain_event entry 8 rfl
          · exact plain_event entry 9 rfl
        · exact ih (by omega) tail
      · exact hit_granted entry rest

private theorem call_granted {mapping : LinuxMapping} {base : Address} {s : Machine}
    (entry : Entry mapping s base) {ev : Access} (mem : ev ∈ callTrace mapping s base) :
    Granted mapping base s ev := by
  simp only [callTrace, List.mem_cons] at mem
  rcases mem with rfl | tail
  · exact plain_event entry 0 rfl
  · exact loop_granted entry (by decide : 0 + 32 ≤ 32) tail

private theorem completed {mapping : LinuxMapping} {s : Machine} {base : Address}
    (entry : Entry mapping s base) :
    ∃ t, Completed base s t (callTrace mapping s base) ∧ t.regs.get? .x10 = some (BitVec.ofNat 64
        (reference (readNodeId mapping (pointer s)) (readNodeId mapping (rightPointer s)))) := by
  obtain ⟨t, run, ret, value⟩ := replay entry
  refine ⟨t, ⟨run, ret, ?_⟩, value⟩
  intro ev mem eq
  exact entry.linkOutside (eq ▸ (call_granted entry mem).1)

private theorem completed_facts {mapping : LinuxMapping} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry mapping s base) (run : Completed base s t trace) :
    trace = callTrace mapping s base ∧ t.regs.get? .x10 = some (BitVec.ofNat 64
      (reference (readNodeId mapping (pointer s)) (readNodeId mapping (rightPointer s)))) := by
  obtain ⟨_, canonicalRun, value⟩ := completed entry
  obtain ⟨rfl, rfl⟩ := complete_unique run canonicalRun
  exact ⟨rfl, value⟩


private theorem shift_length (base : Address) (n : Nat) :
    (List.replicate n (shiftTrace base)).flatten.length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    change 3 + 3 * n = 3 * (n + 1)
    omega

private theorem loop_length (base a b : Address) (word : Nat → BitVec 8) (i n : Nat) :
    (loopTrace base a b word i n).length ≤ 9 * n + 26 := by
  induction n generalizing i with
  | zero => change 2 ≤ 26; decide
  | succ n ih =>
    rw [loopTrace, List.length_append]
    split
    · simp only [scanTrace, missTrace, List.length_append, List.length_cons, List.length_nil]
      have tail := ih (i + 1)
      omega
    · simp only [scanTrace, hitTrace, List.length_append, List.length_cons, List.length_nil, shift_length]
      have maxBits : bitLength (word i) ≤ 8 := bitLength_bound (word i) 8
      omega

private theorem call_length (mapping : LinuxMapping) (s : Machine) (base : Address) :
    (callTrace mapping s base).length ≤ 315 := by
  simp only [callTrace, List.length_cons]
  have n := loop_length base (pointer s) (rightPointer s)
    (differingByte mapping (pointer s) (rightPointer s)) 0 32
  omega

private theorem same_loopTrace {base a b : Address} {word other : Nat → BitVec 8} {i n : Nat}
    (same : ∀ j, i ≤ j → j < i + n → word j = other j) :
    loopTrace base a b word i n = loopTrace base a b other i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, same i (by omega) (by omega)]
    rw [ih (fun j lower upper => same j (by omega) (by omega))]

private theorem same_trace {left right : LinuxMapping} {base : Address} {a b : Machine}
    (same : SamePublic left right a b) : callTrace left a base = callTrace right b base := by
  have lp := same.1.1
  have rp := same.1.2.1
  simp only [callTrace, lp, rp]
  rw [same_loopTrace]
  intro i _ inside
  obtain ⟨l, r⟩ := same.2 i (by omega)
  simp only [lp, rp] at l r
  simp only [differingByte, l, r]

private theorem same_prefix {left right : LinuxMapping} {a b : Address} {i n : Nat}
    (same : ∀ j, i ≤ j → j < i + n → idByte left a j = idByte right b j) :
    nodePrefix left a i n = nodePrefix right b i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [nodePrefix, nodePrefix, same i (by omega) (by omega),
      ih (fun j lower upper => same j (by omega) (by omega))]

private theorem same_value {left right : LinuxMapping} {a b : Machine} (same : SamePublic left right a b) :
    reference (readNodeId left (pointer a)) (readNodeId left (rightPointer a)) =
      reference (readNodeId right (pointer b)) (readNodeId right (rightPointer b)) := by
  have leftID := same_prefix (i := 0) (n := 32) (fun j _ upper => (same.2 j (by omega)).1)
  have rightID := same_prefix (i := 0) (n := 32) (fun j _ upper => (same.2 j (by omega)).2)
  simp only [readNodeId, leftID, rightID]

private theorem stable_public {left right : LinuxMapping} {base : Address} {a b : Machine}
    (entry : Entry left a base) (args : SameArguments a b) (loan : StableLoan base a left right) :
    SamePublic left right a b := by
  refine ⟨args, ?_⟩
  intro i hi
  refine ⟨?_, ?_⟩
  · simp only [idByte, ← args.1]
    exact loan _ (.inr (.inl (in_region (region := byteLoan (pointer a)) entry.leftExtent i hi)))
  · simp only [idByte, ← args.2.1]
    exact loan _ (.inr (.inr (in_region (region := byteLoan (rightPointer a)) entry.rightExtent i hi)))

private theorem reference_result : requirements.reference := by
  intro mapping s base t trace entry run
  exact (completed_facts entry run).2

private theorem abi : requirements.abi := by
  intro mapping s base t trace entry run
  have frame := run.1.frame
  exact ⟨run.2.1, frame.protectedRegisters .x2 rfl, frame.protectedRegisters .x1 rfl, frame⟩

private theorem memory_safety : requirements.memorySafety := by
  intro mapping s base t trace entry run
  exact ⟨fun _ h => call_granted entry ((completed_facts entry run).1 ▸ h), run.1.frame.memory⟩

private theorem termination : requirements.termination := by
  intro mapping s base entry
  obtain ⟨t, run, _⟩ := completed entry
  exact ⟨t, callTrace mapping s base, run, call_length mapping s base, fun _ _ other => complete_unique other run⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro mapping s base t trace writes entry run peer event member
    obtain ⟨_, grantCode, grantData⟩ := (memory_safety mapping s base t trace entry run).1 event member
    refine ⟨fun g hg j hj h => peer _ h (.inl (grantCode g hg j hj).1), ?_⟩
    intro addr read h
    exact peer _ h (.inr (grantData addr read).1)
  · intro left right a b base t trace ea eb args stable original
    have same := stable_public ea args stable
    obtain ⟨u, later, value⟩ := completed eb
    obtain ⟨traceEq, result⟩ := completed_facts ea original
    rw [traceEq, same_trace (base := base) same]
    exact ⟨u, later, value.trans ((congrArg (fun n => some (BitVec.ofNat 64 n)) (same_value same).symm).trans
      result.symm), later.1.frame.memory⟩

private theorem public_trace : requirements.publicTrace := by
  intro left right a b base af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).1, (completed_facts eb hb).1, same_trace same]

private theorem disclosure : requirements.disclosure := by
  intro left right a b base af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).2, (completed_facts eb hb).2, same_value same, ha.2.1, hb.2.1]
  exact ⟨rfl, congrArg some same.1.2.2.1, public_trace left right a b base af bf ta tb ea eb same ha hb⟩

private theorem timing : requirements.timing := by
  intro latency left right a b base af bf ta tb ea eb same ha hb
  rw [public_trace left right a b base af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ _ run => run.frame⟩
  intro site member
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem verified : EqualStatement where
  reference := reference_result
  abi := abi
  memorySafety := memory_safety
  termination := termination
  concurrency := concurrency
  publicTrace := public_trace
  disclosure := disclosure
  timing := timing
  effects := effects

end Discv5.LogDistance.RISCV64

theorem RISCV64.discv5_log_distance.equal : Discv5.LogDistance.RISCV64.EqualStatement :=
  Discv5.LogDistance.RISCV64.verified
