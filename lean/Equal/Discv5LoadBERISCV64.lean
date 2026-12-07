import Requirements.Discv5LoadBERISCV64
import Proofs.Discv5LoadBERISCV64Replay

namespace Discv5.LoadBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem in_region {region : Region} (valid : region.Valid) (i : Nat) (hi : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem loop_observed_site {base address : Address} {n : Nat} {event : Access}
    (seen : event ∈ loopTrace base address n) :
    ∃ site ∈ sites, ∃ input, event = observe (base + BitVec.ofNat 64 site.offset) site input := by
  induction n generalizing address with
  | zero =>
    obtain ⟨i, _, eq⟩ := List.mem_map.mp seen
    exact ⟨siteAt i, List.getElem_mem i.isLt, 0, eq.symm⟩
  | succ n ih =>
    rw [loopTrace, List.mem_append] at seen
    rcases seen with round | remaining
    · obtain ⟨i, _, eq⟩ := List.mem_map.mp round
      exact ⟨siteAt i, List.getElem_mem i.isLt, address, eq.symm⟩
    · exact ih remaining

private theorem call_observed_site {base address : Address} {n : Nat} {event : Access}
    (seen : event ∈ callTrace base address n) :
    ∃ site ∈ sites, ∃ input, event = observe (base + BitVec.ofNat 64 site.offset) site input := by
  simp only [callTrace, List.mem_cons] at seen
  rcases seen with rfl | tail
  · refine ⟨siteAt 0, List.getElem_mem (by decide), address, ?_⟩
    have z : (siteAt (0 : Fin 10)).offset = 0 := rfl
    rw [z]
    simp
  · exact loop_observed_site tail

private theorem loop_data_offset {base pointer address : Address} {n : Nat} {event : Access}
    (seen : event ∈ loopTrace base pointer n) (read : event.data = some address) :
    ∃ i < n, address = pointer + BitVec.ofNat 64 i := by
  induction n generalizing pointer with
  | zero =>
    have none : event.data = none := by
      simp only [loopTrace, finishTrace, doneSites, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl | rfl <;> rfl
    simp [none] at read
  | succ k ih =>
    rw [loopTrace, List.mem_append] at seen
    rcases seen with round | rest
    · simp only [roundTrace, roundSites, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | change (none : Option Address) = some address at read
          contradiction
        | change some pointer = some address at read
          exact ⟨0, by omega, by simpa using (Option.some.inj read).symm⟩
    · obtain ⟨i, hi, offset⟩ := ih rest
      exact ⟨1 + i, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using offset⟩

private theorem call_data_offset {base pointer address : Address} {n : Nat} {event : Access}
    (seen : event ∈ callTrace base pointer n) (read : event.data = some address) :
    ∃ i < n, address = pointer + BitVec.ofNat 64 i := by
  simp only [callTrace, List.mem_cons] at seen
  rcases seen with rfl | rest
  · simp [observe, siteAt, sites] at read
  · exact loop_data_offset rest read

private theorem observed_granules_in_code {base : Address} {site : Site}
    (valid : (textRegion base).Valid) (present : site ∈ sites) (aligned : base.toNat % 4 = 0)
    {g : Address × Nat}
    (hg : g ∈ granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding) :
    Span (textRegion base) g.1 g.2 := by
  obtain ⟨_, within2, withinWord, _⟩ := site_geometry present
  have valid' := valid
  change base.toNat + Image.riscv64Bytes.length ≤ 2 ^ 64 at valid'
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
    exact address_span valid (withinWord isWord)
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
      · have extended : site.offset + 4 ≤ Image.riscv64Bytes.length := by
          simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at present
          rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | contradiction | decide +kernel
        have upper : base + BitVec.ofNat 64 site.offset + 2#64 =
            base + BitVec.ofNat 64 (site.offset + 2) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        change Span (textRegion base) (base + BitVec.ofNat 64 site.offset + 2#64) 2
        rw [upper]
        exact address_span valid extended

private theorem call_granted {mapping : LinuxMapping} {initial : Machine} {base : Address} {n : Nat}
    (entry : Entry mapping initial base n) {event : Access}
    (seen : event ∈ callTrace base (pointer initial) n) : Granted mapping base initial n event := by
  obtain ⟨site, present, input, obs⟩ := call_observed_site seen
  obtain ⟨_, width, _, _⟩ := site_geometry present
  refine ⟨?_, ?_, ?_⟩
  · rw [obs]
    exact in_region (region := textRegion base) entry.codeExtent site.offset
      (show site.offset < Image.riscv64Bytes.length from by omega)
  · intro granule member i hi
    rw [obs] at member
    have granted := observed_granules_in_code entry.codeExtent present entry.codeAlignment member i hi
    exact ⟨granted, entry.platform.execGrant _ granted⟩
  · intro address read
    obtain ⟨i, inside, rfl⟩ := call_data_offset seen read
    have granted := in_region (region := byteLoan (pointer initial) n) entry.inputExtent i inside
    exact ⟨granted, entry.platform.readGrant _ granted⟩

private theorem site_injective {first second : Site} (a : first ∈ sites) (b : second ∈ sites)
    (sameOffset : first.offset = second.offset) : first = second := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at a b
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | contradiction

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
  obtain ⟨_, aWidth, _, _⟩ := site_geometry aSite
  obtain ⟨_, bWidth, _, _⟩ := site_geometry bSite
  change a.offset + 2 ≤ 24 at aWidth
  change b.offset + 2 ≤ 24 at bWidth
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

private theorem usable_replay {m : LinuxMapping} {s : Machine} {base : Address} {n : Nat}
    (entry : Entry m s base n) :
    ∃ final, Completed base s final (callTrace base (pointer s) n) ∧
      (pointer final).toNat = reference (inputBytes m (pointer s) n) ∧ EnvironmentSame s final ∧
      ScratchResult s final (inputBytes m (pointer s) n) := by
  obtain ⟨final, run, returned, value, preserved, scratch⟩ := replay_with_scratch entry
  refine ⟨final, ⟨run, returned, ?_⟩, value, preserved, scratch⟩
  intro event seen eq
  exact entry.linkOutside (eq ▸ (call_granted entry seen).1)

private theorem replay_facts {m : LinuxMapping} {s final : Machine} {base : Address} {n : Nat}
    {trace : List Access} (entry : Entry m s base n) (run : Completed base s final trace) :
    trace = callTrace base (pointer s) n ∧
      (pointer final).toNat = reference (inputBytes m (pointer s) n) ∧ EnvironmentSame s final ∧
      ScratchResult s final (inputBytes m (pointer s) n) := by
  obtain ⟨expected, execution, value, preserved, scratch⟩ := usable_replay entry
  obtain ⟨rfl, rfl⟩ := complete_unique run execution
  exact ⟨rfl, value, preserved, scratch⟩

private theorem trace_length (base address : Address) (n : Nat) :
    (callTrace base address n).length = 7 * n + 4 := by
  have loop (address : Address) (n : Nat) : (loopTrace base address n).length = 7 * n + 3 := by
    induction n generalizing address with
    | zero => rfl
    | succ n ih =>
      have roundLength : (roundTrace base address).length = 7 := rfl
      simp [loopTrace, roundLength, ih]
      omega
  simp [callTrace, loop]

private theorem same_public_trace {left right : LinuxMapping} {a b af bf : Machine} {base : Address}
    {n : Nat} {ta tb : List Access} (ea : Entry left a base n) (eb : Entry right b base n)
    (same : SamePublic a b) (ha : Completed base a af ta) (hb : Completed base b bf tb) :
    ta = tb := by
  rw [(replay_facts ea ha).1, (replay_facts eb hb).1, same.1]

private theorem same_payload {left right : LinuxMapping} {address : Address} {n : Nat}
    (unchanged : ∀ i < n, left.byteAt (address + BitVec.ofNat 64 i) =
      right.byteAt (address + BitVec.ofNat 64 i)) :
    inputBytes left address n = inputBytes right address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have first : left.byteAt address = right.byteAt address := by simpa using unchanged 0 (by omega)
    have rest := ih (address := address + 1#64) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using unchanged (1 + i) (by omega))
    simp [inputBytes, first, rest]

private theorem lastByte_irrelevant {a b : Option (BitVec 64)} {bytes : List UInt8}
    (nonempty : bytes ≠ []) : lastByte a bytes = lastByte b bytes := by
  cases bytes with
  | nil => contradiction
  | cons => rfl

private theorem inputBytes_empty_iff (mapping : LinuxMapping) (p : Address) (n : Nat) :
    inputBytes mapping p n = [] ↔ n = 0 := by
  cases n <;> simp [inputBytes]

private theorem model_reference : requirements.reference := by
  intro mapping initial base n final trace entry run
  have facts := replay_facts entry run
  exact ⟨facts.2.1, facts.2.2.2⟩

private theorem model_abi : requirements.abi := by
  intro mapping initial base n final trace entry run
  have frame := run.1.preserves
  exact ⟨run.2.1, frame.protectedRegisters .x2 rfl, frame.protectedRegisters .x1 rfl, frame⟩

private theorem model_memory : requirements.memorySafety := by
  intro mapping initial base n final trace entry run
  rw [(replay_facts entry run).1]
  exact ⟨fun _ => call_granted entry, run.1.preserves.memory⟩

private theorem model_termination : requirements.termination := by
  intro mapping initial base n entry
  obtain ⟨final, run, _, _, _⟩ := usable_replay entry
  have length := trace_length base (pointer initial) n
  have size := entry.size
  refine ⟨final, _, run, length, ?_, fun _ _ other => complete_unique other run⟩
  omega

private theorem model_concurrency : requirements.concurrency := by
  constructor
  · intro mapping initial base n final trace writes entry run peer event seen
    have grant := (model_memory mapping initial base n final trace entry run).1 event seen
    refine ⟨?_, ?_⟩
    · intro granule member i bound conflicting
      exact (peer _ conflicting).1 ((grant.2.1 granule member i bound).1)
    · intro address read conflicting
      exact (peer _ conflicting).2 ((grant.2.2 address read).1)
  · intro m other initial alternative base n final trace entry alt same stable run
    obtain ⟨altFinal, altRun, altValue, altPreserves, _⟩ := usable_replay alt
    have traceEq := same_public_trace entry alt same run altRun
    have payload : inputBytes m (pointer initial) n = inputBytes other (pointer alternative) n := by
      rw [← same.1]
      apply same_payload
      intro i inside
      exact stable _ (.inr (in_region (region := byteLoan (pointer initial) n) entry.inputExtent i inside))
    have initialValue := (replay_facts entry run).2.1
    refine ⟨altFinal, traceEq.symm ▸ altRun, BitVec.eq_of_toNat_eq ?_, altPreserves.memory⟩
    exact altValue.trans ((congrArg reference payload).symm.trans initialValue.symm)

private theorem model_disclosure : requirements.disclosure := by
  intro left right a b base n af bf ta tb ea eb same payload ha hb
  obtain ⟨valueA, scratchA⟩ := model_reference left a base n af ta ea ha
  obtain ⟨valueB, scratchB⟩ := model_reference right b base n bf tb eb hb
  have result : pointer af = pointer bf :=
    BitVec.eq_of_toNat_eq (valueA.trans ((congrArg reference payload).trans valueB.symm))
  refine ⟨result, scratchA.count.trans scratchB.count.symm, ?_, ?_,
    ha.2.1.trans ((congrArg some same.2.1).trans hb.2.1.symm), same_public_trace ea eb same ha hb⟩
  · rw [scratchA.accumulator, scratchB.accumulator, scratchA.resultWritten, scratchB.resultWritten, result]
  · split
    · rename_i zero
      have emptyA := (inputBytes_empty_iff left (pointer a) n).2 zero
      have emptyB := (inputBytes_empty_iff right (pointer b) n).2 zero
      rw [scratchA.octet, scratchB.octet, emptyA, emptyB]
      exact ⟨rfl, rfl⟩
    · rename_i nonzero
      have nonempty : inputBytes right (pointer b) n ≠ [] := fun empty =>
        nonzero ((inputBytes_empty_iff right (pointer b) n).1 empty)
      rw [scratchA.octet, scratchB.octet, payload]
      exact lastByte_irrelevant nonempty

private theorem model_timing : requirements.timing := by
  intro latency left right a b base n af bf ta tb ea eb same ha hb
  rw [same_public_trace ea eb same ha hb]

private theorem model_effects : requirements.effects := by
  refine ⟨?_, fun _ _ _ _ run => run.preserves⟩
  intro site member
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

end Discv5.LoadBE.RISCV64

namespace RISCV64.discv5_load_be

/-- Baseline for a linked RV64GC leaf running on the stated Linux U-mode RAM projection. -/
theorem equal : Discv5.LoadBE.RISCV64.EqualStatement := by
  open Discv5.LoadBE.RISCV64 in
  exact ⟨model_reference, model_abi, model_memory, model_termination, model_concurrency,
    fun _ _ _ _ _ _ _ _ _ _ => same_public_trace, model_disclosure, model_timing, model_effects⟩

end RISCV64.discv5_load_be
