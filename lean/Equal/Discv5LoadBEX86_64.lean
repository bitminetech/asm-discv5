import Requirements.Discv5LoadBEX86_64
import Proofs.Discv5LoadBEX86_64

namespace Discv5.LoadBE.X86_64

open X86 Discv5.Baseline

private theorem address_in_region {region : Region} (valid : region.Valid) (i : Nat)
    (inside : i < region.size) : region.Contains (region.base + BitVec.ofNat 64 i) := by
  change region.base.toNat + region.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem site_width {site : Nat × Instr} (member : site ∈ instructionSites) :
    site.1 + site.2.len ≤ byteImage.length := by
  simp only [instructionSites, offsets, instructions, List.zip, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem loop_fetch {base pointer stack : Address} {n : Nat} {a : Access}
    (member : a ∈ loopTrace base pointer stack n) :
    ∃ site : Nat × Instr, site ∈ instructionSites ∧ a.1 = base + BitVec.ofNat 64 site.1 := by
  induction n generalizing pointer with
  | zero =>
    simp only [loopTrace, returnTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨(2, test), by simp [instructionSites, offsets, instructions], rfl⟩
    · exact ⟨(5, branch), by simp [instructionSites, offsets, instructions], rfl⟩
    · exact ⟨(25, ret), by simp [instructionSites, offsets, instructions], rfl⟩
  | succ n ih =>
    rw [loopTrace, List.mem_append] at member
    rcases member with round | tail
    · simp only [roundTrace, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(2, test), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(5, branch), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(7, shiftByte), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(11, loadByte), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(14, combine), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(17, advancePointer), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(20, decreaseCount), by simp [instructionSites, offsets, instructions], rfl⟩
      · exact ⟨(23, again), by simp [instructionSites, offsets, instructions], rfl⟩
    · exact ih tail

private theorem call_fetch {base pointer stack : Address} {n : Nat} {a : Access}
    (member : a ∈ callTrace base pointer stack n) :
    ∃ site : Nat × Instr, site ∈ instructionSites ∧ a.1 = base + BitVec.ofNat 64 site.1 := by
  simp only [callTrace, List.mem_cons] at member
  rcases member with rfl | tail
  · exact ⟨(0, clear), by simp [instructionSites, offsets, instructions], by simp⟩
  · exact loop_fetch tail

private theorem loop_reads {base pointer stack : Address} {n : Nat} {a : Access}
    (member : a ∈ loopTrace base pointer stack n) {address : Address} {width : Nat}
    (reads : a.2 = some (address, width)) :
    (∃ i < n, address = pointer + BitVec.ofNat 64 i ∧ width = 1) ∨ (address = stack ∧ width = 8) := by
  induction n generalizing pointer with
  | zero =>
    simp only [loopTrace, returnTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp_all
  | succ n ih =>
    rw [loopTrace, List.mem_append] at member
    rcases member with round | tail
    · simp only [roundTrace, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp at reads
      exact .inl ⟨0, by omega, by simpa using reads.1.symm, reads.2.symm⟩
    · rcases ih tail with ⟨i, hi, addr, width⟩ | retRead
      · refine .inl ⟨1 + i, by omega, ?_, width⟩
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using addr
      · exact .inr retRead

private theorem fetched_bytes_granted {authority : Authority} {s : Cpu} {n : Nat}
    (entry : Entry authority s n) {site : Nat × Instr} (member : site ∈ instructionSites)
    (i : Nat) (hi : i < site.2.len) :
    let address := s.rip + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i
    (code s).Contains address ∧ authority.executable address := by
  have width := site_width member
  have belongs : (code s).Contains (s.rip + BitVec.ofNat 64 site.1 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact address_in_region (region := code s) entry.codeExtent (site.1 + i)
      (show site.1 + i < byteImage.length from by omega)
  exact ⟨belongs, entry.executable _ belongs⟩

private theorem call_granted {authority : Authority} {s : Cpu} {n : Nat}
    (entry : Entry authority s n) {a : Access} (member : a ∈ callTrace s.rip s.regs.rdi s.regs.rsp n) :
    Granted authority s n a := by
  obtain ⟨site, present, here⟩ := call_fetch member
  refine ⟨⟨site, present, here, ?_⟩, ?_⟩
  · intro i hi
    rw [here]
    exact fetched_bytes_granted entry present i hi
  · intro address width reads
    simp only [callTrace, List.mem_cons] at member
    rcases member with rfl | remaining
    · simp at reads
    · rcases loop_reads remaining reads with ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have allowed := address_in_region (region := borrowed s n) entry.inputExtent i hi
        exact .inl ⟨rfl, allowed, entry.inputReadable _ allowed⟩
      · refine .inr ⟨rfl, rfl, fun i hi => ?_⟩
        have allowed := address_in_region (region := returnWord s) entry.stackExtent i hi
        exact ⟨allowed, entry.stackReadable _ allowed⟩

private theorem transfer_memory {base : Address} {s t : Cpu} {trace : List Access}
    (run : Retires base s trace t) : t.mem = s.mem := by
  induction run with
  | done => rfl
  | next _ _ _ _ memory _ ih => exact ih.trans memory

private theorem replay_until_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (first : Retires base s xs a) (second : Retires base s ys b)
    (leftReturned : a.rip = stop) (rightReturned : b.rip = stop)
    (leftInside : ∀ item ∈ xs, item.1 ≠ stop) (rightInside : ∀ item ∈ ys, item.1 ≠ stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next =>
      exact False.elim (rightInside _ List.mem_cons_self leftReturned)
  | next instr _ fetched _ _ rest ih =>
    cases second with
    | done => exact False.elim (leftInside _ List.mem_cons_self rightReturned)
    | next alternate _ otherFetch _ _ otherRest =>
      cases Option.some.inj (fetched.symm.trans otherFetch)
      obtain ⟨rfl, rfl⟩ := ih otherRest leftReturned rightReturned
        (fun item hi => leftInside item (List.mem_cons_of_mem _ hi))
        (fun item hi => rightInside item (List.mem_cons_of_mem _ hi))
      exact ⟨rfl, rfl⟩

private theorem complete_unique {s a b : Cpu} {xs ys : List Access}
    (ha : Completed s a xs) (hb : Completed s b ys) : a = b ∧ xs = ys :=
  replay_until_unique ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2

private theorem usable_replay {authority : Authority} {s : Cpu} {n : Nat}
    (entry : Entry authority s n) :
    ∃ final, Completed s final (callTrace s.rip s.regs.rdi s.regs.rsp n) ∧
      final.regs.rax.toNat = reference (payload s n) ∧ Returns s final ∧
      ScratchResult s final n (payload s n) := by
  obtain ⟨final, run, value, returns, scratch⟩ :=
    replay_with_scratch s n entry.size entry.loaded entry.running entry.count
      entry.exitTarget entry.loopTarget entry.returnTarget
  refine ⟨final, ⟨run, returns.address, ?_⟩, value, returns, scratch⟩
  intro a member exit
  obtain ⟨site, present, here⟩ := call_fetch member
  have positive : 0 < site.2.len := by
    simp only [instructionSites, offsets, instructions, List.zip, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have allowed := fetched_bytes_granted entry present 0 positive
  exact entry.returnsOutside (exit ▸ (by simpa [here] using allowed.1 : (code s).Contains a.1))

private theorem replay_facts {authority : Authority} {s : Cpu} {n : Nat} {final : Cpu}
    {trace : List Access} (entry : Entry authority s n) (run : Completed s final trace) :
    trace = callTrace s.rip s.regs.rdi s.regs.rsp n ∧ final.regs.rax.toNat = reference (payload s n) ∧
      Returns s final ∧ ScratchResult s final n (payload s n) := by
  obtain ⟨expected, complete, value, returns, scratch⟩ := usable_replay entry
  obtain ⟨rfl, rfl⟩ := complete_unique run complete
  exact ⟨rfl, value, returns, scratch⟩

theorem completed_trace {authority : Authority} {s final : Cpu} {n : Nat}
    {trace : List Access} (entry : Entry authority s n) (run : Completed s final trace) :
    trace = callTrace s.rip s.regs.rdi s.regs.rsp n :=
  (replay_facts entry run).1

private theorem readN_stable {s other : Mem} {address : Address} {n : Nat}
    (stable : ∀ i < n, other.read (address + BitVec.ofNat 64 i) =
      s.read (address + BitVec.ofNat 64 i)) : other.readN address n = s.readN address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have head : other.read address = s.read address := by simpa using stable 0 (by omega)
    have tail := ih (address := address + 1#64) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using stable (1 + i) (by omega))
    simp [Mem.readN, head, tail]

private theorem inputBytes_stable {s other : Mem} {address : Address} {n : Nat}
    (stable : ∀ i < n, other.read (address + BitVec.ofNat 64 i) =
      s.read (address + BitVec.ofNat 64 i)) : inputBytes other address n = inputBytes s address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have head : other.read address = s.read address := by simpa using stable 0 (by omega)
    have tail := ih (address := address + 1#64) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using stable (1 + i) (by omega))
    simp [inputBytes, head, tail]

private theorem independent_peer_memory {authority : Authority} {s final : Cpu} {n : Nat}
    {trace : List Access} {other : Mem} (entry : Entry authority s n)
    (stable : StableLoan s n other) (run : Completed s final trace) :
    ∃ otherFinal, Completed {s with mem := other} otherFinal trace ∧
      otherFinal.regs.rax = final.regs.rax ∧ otherFinal.mem = other := by
  let changed := {s with mem := other}
  have sameLink : continuation changed = continuation s := by
    apply readN_stable (n := 8)
    intro i hi
    exact stable _ (.inr (.inr (address_in_region (region := returnWord s) entry.stackExtent i hi)))
  have samePayload : payload changed n = payload s n :=
    inputBytes_stable (fun i hi =>
      stable _ (.inr (.inl (address_in_region (region := borrowed s n) entry.inputExtent i hi))))
  have sameImage : ImageLoaded changed.rip changed.mem := by
    unfold ImageLoaded
    rw [← entry.loaded]
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (stable _ (.inl (address_in_region (region := code s) entry.codeExtent i (List.mem_range.mp hi))))
  have changedEntry : Entry authority changed n := by
    refine ⟨entry.running, entry.size, entry.count, sameImage, entry.codeExtent, entry.inputExtent,
      entry.stackExtent, entry.stackAlignment, entry.directionClear, entry.returnStackCanonical, entry.exitTarget,
      entry.loopTarget, ?_, entry.executable, entry.inputReadable, entry.stackReadable, ?_, ?_⟩
    · exact sameLink.symm ▸ entry.returnTarget
    · exact sameLink.symm ▸ entry.returnsOutside
    · exact sameLink.symm ▸ entry.returnExecutable
  obtain ⟨otherFinal, otherRun, otherValue, otherReturns, _⟩ := usable_replay changedEntry
  obtain ⟨traceEq, value, _, _⟩ := replay_facts entry run
  rw [traceEq]
  have memory := congrArg Cpu.mem otherReturns.ambient
  refine ⟨otherFinal, otherRun, BitVec.eq_of_toNat_eq ?_, memory⟩
  exact otherValue.trans ((congrArg reference samePayload).trans value.symm)

private theorem trace_public {leftAuthor rightAuthor : Authority} {a b af bf : Cpu} {n : Nat}
    {ta tb : List Access} (left : Entry leftAuthor a n) (right : Entry rightAuthor b n)
    (same : SamePublic a b) (ha : Completed a af ta) (hb : Completed b bf tb) : ta = tb := by
  rw [(replay_facts left ha).1, (replay_facts right hb).1, same.1, same.2.1, same.2.2.1]

private theorem model_reference : requirements.reference := by
  intro authority s n final trace entry run
  obtain ⟨_, value, _, scratch⟩ := replay_facts entry run
  exact ⟨value, scratch⟩

private theorem model_abi : requirements.abi := by
  intro authority s n final trace entry run
  have returns := (replay_facts entry run).2.2.1
  have status := congrArg Cpu.ms returns.ambient
  exact ⟨returns.address, returns.stack, status.trans entry.running, returns⟩

private theorem model_memory : requirements.memorySafety := by
  intro authority s n final trace entry run
  rw [(replay_facts entry run).1]
  exact ⟨fun _ => call_granted entry, transfer_memory run.1⟩

private theorem model_termination : requirements.termination := by
  intro authority s n entry
  obtain ⟨final, complete, _, _, _⟩ := usable_replay entry
  have size := entry.size
  have length := callTrace_length s.rip s.regs.rdi s.regs.rsp n
  refine ⟨final, _, complete, length, ?_, fun _ _ other => complete_unique other complete⟩
  omega

private theorem model_concurrency : requirements.concurrency := by
  constructor
  · intro authority s n final trace writes entry run peer a observed
    have grant := ((model_memory authority s n final trace entry run).1 a observed).2
    refine ⟨?_, ?_⟩
    · intro site joins ip j jBound conflict
      rw [ip] at conflict
      exact (peer _ conflict).1 (fetched_bytes_granted entry joins j jBound).1
    · intro address width reads j jBound conflict
      rcases grant address width reads with ⟨rfl, allowed, _⟩ | ⟨rfl, rfl, allowed⟩
      · have zero : j = 0 := by omega
        subst j
        have member : address ∈ writes := by simpa using conflict
        exact (peer _ member).2.1 allowed
      · exact (peer _ conflict).2.2 (allowed j jBound).1
  · intro authority s n other final trace entry stable run
    exact independent_peer_memory entry stable run

private theorem lastByte_irrelevant {left right : Val} {bytes : List UInt8} (nonempty : bytes ≠ []) :
    lastByte left bytes = lastByte right bytes := by
  cases bytes with
  | nil => contradiction
  | cons => rfl

private theorem inputBytes_empty_iff (memory : Mem) (pointer : Address) (n : Nat) :
    inputBytes memory pointer n = [] ↔ n = 0 := by
  cases n <;> simp [inputBytes]

private theorem model_disclosure : requirements.disclosure := by
  intro authorityA authorityB a b n af bf ta tb ea eb same contents ra rb
  obtain ⟨valueA, scratchA⟩ := model_reference authorityA a n af ta ea ra
  obtain ⟨valueB, scratchB⟩ := model_reference authorityB b n bf tb eb rb
  have rax := BitVec.eq_of_toNat_eq (valueA.trans ((congrArg reference contents).trans valueB.symm))
  have rdi := scratchA.pointer.trans
    ((congrArg (· + BitVec.ofNat 64 n) same.2.1).trans scratchB.pointer.symm)
  have flagsA := (replay_facts ea ra).2.2.1.definedFlags
  have flagsB := (replay_facts eb rb).2.2.1.definedFlags
  have flagsEq : { af.flags with af := false } = { bf.flags with af := false } := by
    rw [flagsA, flagsB, ea.directionClear, eb.directionClear]
  refine ⟨rax, scratchA.count.trans scratchB.count.symm, rdi, ?_,
    ra.2.1.trans (same.2.2.2.trans rb.2.1.symm), trace_public ea eb same ra rb, flagsEq⟩
  split
  · rename_i zero
    have emptyA := (inputBytes_empty_iff a.mem a.regs.rdi n).2 zero
    have emptyB := (inputBytes_empty_iff b.mem b.regs.rdi n).2 zero
    exact ⟨scratchA.octet.trans (congrArg _ emptyA), scratchB.octet.trans (congrArg _ emptyB)⟩
  · rename_i nonzero
    have nonempty : payload b n ≠ [] := fun empty =>
      nonzero ((inputBytes_empty_iff b.mem b.regs.rdi n).1 empty)
    rw [scratchA.octet, scratchB.octet, contents]
    exact lastByte_irrelevant nonempty

private theorem model_timing : requirements.timing := by
  intro latency leftAuthority rightAuthority a b n af bf ta tb ea eb same ra rb
  rw [trace_public ea eb same ra rb]

private theorem model_effects : requirements.effects := by
  refine ⟨?_, ?_, ?_⟩
  · intro i member
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | trivial
  · intro s middle trace run
    exact transfer_memory run
  · intro authority s n final trace entry run
    exact (replay_facts entry run).2.2.1

end Discv5.LoadBE.X86_64

namespace X86_64.discv5_load_be

/-- Baseline for the loaded x86-64 leaf under the declared executable/read mappings. -/
theorem equal : Discv5.LoadBE.X86_64.EqualStatement := by
  open Discv5.LoadBE.X86_64 in
  exact ⟨model_reference, model_abi, model_memory, model_termination, model_concurrency,
    fun _ _ _ _ _ _ _ _ _ => trace_public, model_disclosure, model_timing, model_effects⟩

end X86_64.discv5_load_be
