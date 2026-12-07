import Requirements.Discv5LogDistanceX86_64
import Proofs.Discv5LogDistanceX86_64

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.X86_64

open X86 Discv5.Baseline

private theorem in_region {r : Region} (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2 ^ 64 by omega)]
  omega

private theorem site_width {site : Nat × Instr} (member : site ∈ instructionSites) :
    0 < site.2.len ∧ site.1 + site.2.len ≤ 52 := by
  simp only [instructionSites, offsets, instructions, List.zip, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem site_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {site : Nat × Instr} (member : site ∈ instructionSites) {ip : Address}
    (pc : ip = s.rip + BitVec.ofNat 64 site.1) (j : Nat) (small : j < site.2.len) :
    (code s).Contains (ip + BitVec.ofNat 64 j) ∧ authority.executable (ip + BitVec.ofNat 64 j) := by
  have inside : (code s).Contains (ip + BitVec.ofNat 64 j) := by
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply in_region entry.codeExtent
    have bound := (site_width member).2
    change _ < 52
    omega
  exact ⟨inside, entry.executable _ inside⟩

private theorem code_event {authority : Authority} {s : Cpu} (entry : Entry authority s) (k : Fin 17)
    {ev : Access} (site : ev.1 = s.rip + BitVec.ofNat 64 offsets[k.val]!)
    (data : ∀ addr width, ev.2 = some (addr, width) → DataGrant authority s addr width) :
    Granted authority s ev := by
  have members (i : Fin 17) : (offsets[i.val]!, instructions[i.val]!) ∈ instructionSites := by
    have bound : i.val < instructionSites.length := i.isLt
    have item := List.getElem_mem (l := instructionSites) bound
    unfold instructionSites at item
    rw [List.getElem_zip] at item
    simpa only [getElem!_pos offsets i.val (show i.val < offsets.length from i.isLt),
      getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)] using item
  exact ⟨⟨(offsets[k.val]!, instructions[k.val]!), members k, site,
    site_grant entry (members k) site⟩, data⟩

private theorem plain_event {authority : Authority} {s : Cpu} (entry : Entry authority s) (k : Fin 17) :
    Granted authority s (s.rip + BitVec.ofNat 64 offsets[k.val]!, none) :=
  code_event entry k rfl (by simp)

private theorem loan_event {authority : Authority} {s : Cpu} (entry : Entry authority s) (k : Fin 17)
    (r : Region) (sub : r = leftBuffer s ∨ r = rightBuffer s ∨ r = stackSlot s)
    (i : Nat) (bound : i + 8 ≤ r.size) :
    Granted authority s (s.rip + BitVec.ofNat 64 offsets[k.val]!, some (r.base + BitVec.ofNat 64 i, 8)) := by
  apply code_event entry k rfl
  intro addr width observed
  injection observed with pair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  have within (j : Nat) (hj : j < 8) :
      r.Contains (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    have extent : r.Valid := by
      rcases sub with rfl | rfl | rfl
      · exact entry.leftExtent
      · exact entry.rightExtent
      · exact entry.stackExtent
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact in_region extent (i + j) (by omega)
  refine ⟨rfl, r, sub, ?_⟩
  intro j hj
  refine ⟨within j hj, ?_⟩
  rcases sub with rfl | rfl | rfl
  · exact entry.leftReadable _ (within j hj)
  · exact entry.rightReadable _ (within j hj)
  · exact entry.stackReadable _ (within j hj)

private theorem stack_event {authority : Authority} {s : Cpu} (entry : Entry authority s) (k : Fin 17) :
    Granted authority s (s.rip + BitVec.ofNat 64 offsets[k.val]!, some (s.regs.rsp, 8)) := by
  have zero : (stackSlot s).base + BitVec.ofNat 64 0 = s.regs.rsp := BitVec.add_zero _
  rw [← zero]
  exact loan_event entry k _ (.inr (.inr rfl)) 0 (by change 0 + 8 ≤ 8; decide)

private theorem loop_granted {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {n i : Nat} (bound : i + n ≤ 4) {x : Access}
    (mem : x ∈ loopTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp
      (roundWord s.mem s.regs.rdi s.regs.rsi) i n) : Granted authority s x := by
  induction n generalizing i with
  | zero =>
    simp only [loopTrace, zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact plain_event entry 11
    · exact stack_event entry 12
  | succ n ih =>
    rw [loopTrace, List.mem_append] at mem
    rcases mem with h | h
    · simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact loan_event entry 2 _ (.inl rfl) (8 * i) (by change _ ≤ 32; omega)
      · exact loan_event entry 3 _ (.inr (.inl rfl)) (8 * i) (by change _ ≤ 32; omega)
      · exact plain_event entry 4
      · exact plain_event entry 5
      · exact plain_event entry 6
    · split at h
      · rcases List.mem_append.mp h with skip | rest
        · simp only [missTrace, List.mem_cons, List.not_mem_nil, or_false] at skip
          rcases skip with rfl | rfl | rfl | rfl
          · exact plain_event entry 7
          · exact plain_event entry 8
          · exact plain_event entry 9
          · exact plain_event entry 10
        · exact ih (by omega) rest
      · simp only [hitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact plain_event entry 13
        · exact plain_event entry 14
        · exact plain_event entry 15
        · exact stack_event entry 16

private theorem call_granted {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {ev : Access} (mem : ev ∈ callTrace s) : Granted authority s ev := by
  simp only [callTrace, List.mem_cons] at mem
  rcases mem with rfl | rfl | tail
  · have start := plain_event entry (0 : Fin 17)
    change Granted authority s (s.rip + 0#64, none) at start
    simpa using start
  · exact plain_event entry 1
  · exact loop_granted entry (by decide : 0 + 4 ≤ 4) tail

private theorem loop_length {base a b stack : Address} {w : Nat → BitVec 64} (i n : Nat) :
    (loopTrace base a b stack w i n).length ≤ 9 * n + 2 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [loopTrace, List.length_append]
    split
    · simp only [scanTrace, missTrace, List.length_append, List.length_cons, List.length_nil]
      have rest := ih (i + 1)
      omega
    · simp only [scanTrace, hitTrace, List.length_cons, List.length_nil]
      omega

private theorem call_length (s : Cpu) : (callTrace s).length ≤ 40 := by
  simp only [callTrace, List.length_cons]
  have len := loop_length (base := s.rip) (a := s.regs.rdi) (b := s.regs.rsi)
    (stack := s.regs.rsp) (w := roundWord s.mem s.regs.rdi s.regs.rsi) 0 4
  omega

private theorem replay_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (first : Retires base s xs a) (second : Retires base s ys b)
    (ar : a.rip = stop) (br : b.rip = stop)
    (ax : ∀ ev ∈ xs, ev.1 ≠ stop) (bx : ∀ ev ∈ ys, ev.1 ≠ stop) :
    a = b ∧ xs = ys := by
  induction first generalizing b ys with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next inst _ _ _ _ _ _ => exact False.elim (bx _ List.mem_cons_self ar)
  | next inst live fetch member step frame tail ih =>
    cases second with
    | done => exact False.elim (ax _ List.mem_cons_self br)
    | next otherInst _ otherFetch _ otherStep _ remaining =>
      cases Option.some.inj (fetch.symm.trans otherFetch)
      cases step.symm.trans otherStep
      obtain ⟨rfl, rfl⟩ := ih remaining ar br
        (fun ev h => ax ev (List.mem_cons_of_mem _ h)) (fun ev h => bx ev (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

private theorem complete_unique {s a b : Cpu} {xs ys : List Access}
    (ha : Completed s a xs) (hb : Completed s b ys) : a = b ∧ xs = ys :=
  replay_unique ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2

private theorem completed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ∃ t, Completed s t (callTrace s) ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = BitVec.ofNat 64 (reference (readNodeId s.mem s.regs.rdi) (readNodeId s.mem s.regs.rsi)) := by
  obtain ⟨t, run, ret, stack, result⟩ := replay entry.loaded entry.live entry.loopTarget entry.hitTarget
    entry.returnTarget
  refine ⟨t, ⟨run, ret, ?_⟩, stack, result⟩
  intro ev member eq
  obtain ⟨site, siteMem, _, bytes⟩ := (call_granted entry member).1
  have inside : (code s).Contains ev.1 := by simpa using (bytes 0 (site_width siteMem).1).1
  exact entry.returnOutside (eq ▸ inside)

private theorem completed_facts {authority : Authority} {s t : Cpu} {trace : List Access}
    (entry : Entry authority s) (run : Completed s t trace) :
    trace = callTrace s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax =
      BitVec.ofNat 64 (reference (readNodeId s.mem s.regs.rdi) (readNodeId s.mem s.regs.rsi)) := by
  obtain ⟨_, main, stack, value⟩ := completed entry
  obtain ⟨rfl, rfl⟩ := complete_unique run main
  exact ⟨rfl, stack, value⟩

private theorem loop_public {base a b stack : Address} {first second : Nat → BitVec 64} {i n : Nat}
    (same : ∀ j, i ≤ j → j < i + n → first j = second j) :
    loopTrace base a b stack first i n = loopTrace base a b stack second i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, same i (by omega) (by omega)]
    rw [ih (fun j lower upper => same j (by omega) (by omega))]

private theorem trace_public {a b : Cpu} (same : SamePublic a b) : callTrace a = callTrace b := by
  rcases same with ⟨pc, left, right, stack, _, inputs⟩
  simp only [callTrace, pc, left, right, stack]
  rw [loop_public]
  intro i _ hi
  obtain ⟨l, r⟩ := inputs i (by omega)
  simp [roundWord, left, right] at l r ⊢
  rw [l, r]

private theorem value_public {a b : Cpu} (same : SamePublic a b) :
    reference (readNodeId a.mem a.regs.rdi) (readNodeId a.mem a.regs.rsi) =
    reference (readNodeId b.mem b.regs.rdi) (readNodeId b.mem b.regs.rsi) := by
  have input0 := same.2.2.2.2.2 0 (by decide)
  have input1 := same.2.2.2.2.2 1 (by decide)
  have input2 := same.2.2.2.2.2 2 (by decide)
  have input3 := same.2.2.2.2.2 3 (by decide)
  simp only [readNodeId, input0.1, input1.1, input2.1, input3.1,
    input0.2, input1.2, input2.2, input3.2]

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

private theorem stable_region {s : Cpu} {other : Mem} {r : Region}
    (stable : StableLoan s other) (within : ∀ addr, r.Contains addr → Protected s addr)
    (valid : r.Valid) (i n : Nat) (bound : i + n ≤ r.size) :
    other.readN (r.base + BitVec.ofNat 64 i) n = s.mem.readN (r.base + BitVec.ofNat 64 i) n := by
  apply readN_stable
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stable _ (within _ (in_region valid (i + j) (by omega)))

private theorem transfer_entry {authority : Authority} {s : Cpu} {other : Mem} (entry : Entry authority s)
    (stable : StableLoan s other) : Entry authority {s with mem := other} ∧ SamePublic {s with mem := other} s := by
  let changed := {s with mem := other}
  have sameLink : continuation changed = continuation s := by
    change other.readN s.regs.rsp 8 = s.mem.readN s.regs.rsp 8
    apply readN_stable
    intro i hi
    exact stable _ (.inr (.inr (.inr (in_region (r := stackSlot s) entry.stackExtent i hi))))
  have sameImage : ImageLoaded changed.rip changed.mem := by
    unfold ImageLoaded
    change memoryImage s.rip other = byteImage
    rw [← entry.loaded]
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec
      (stable _ (.inl (in_region (r := code s) entry.codeExtent i (List.mem_range.mp hi))))
  have left (i : Nat) (hi : i < 4) :
      other.readN (s.regs.rdi + BitVec.ofNat 64 (8 * i)) 8 =
        s.mem.readN (s.regs.rdi + BitVec.ofNat 64 (8 * i)) 8 :=
    stable_region (r := leftBuffer s) stable (fun _ h => .inr (.inl h)) entry.leftExtent (8 * i) 8
      (by change _ ≤ 32; omega)
  have right (i : Nat) (hi : i < 4) :
      other.readN (s.regs.rsi + BitVec.ofNat 64 (8 * i)) 8 =
        s.mem.readN (s.regs.rsi + BitVec.ofNat 64 (8 * i)) 8 :=
    stable_region (r := rightBuffer s) stable (fun _ h => .inr (.inr (.inl h))) entry.rightExtent (8 * i) 8
      (by change _ ≤ 32; omega)
  refine ⟨⟨entry.live, sameImage, entry.codeExtent, entry.leftExtent, entry.rightExtent, entry.stackExtent,
    entry.stackAlignment, entry.directionClear, entry.returnStackCanonical, entry.loopTarget,
    entry.hitTarget, ?_, entry.executable, entry.leftReadable, entry.rightReadable, entry.stackReadable,
    ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, sameLink, ?_⟩⟩
  · change canonical (continuation changed) = true
    rw [sameLink]
    exact entry.returnTarget
  · change ¬ (code s).Contains (continuation changed)
    rw [sameLink]
    exact entry.returnOutside
  · change authority.executable (continuation changed)
    rw [sameLink]
    exact entry.returnExecutable
  · intro i hi
    exact ⟨congrArg (Value.bswap .q) (left i hi), congrArg (Value.bswap .q) (right i hi)⟩

private theorem reference_result : requirements.reference := by
  intro authority s t trace entry run
  exact (completed_facts entry run).2.2

private theorem abi : requirements.abi := by
  intro authority s t trace entry run
  exact ⟨run.2.1, (completed_facts entry run).2.1, run.1.running entry.live, run.1.frame⟩

private theorem memory_safety : requirements.memorySafety := by
  intro authority s t trace entry run
  exact ⟨fun _ h => call_granted entry ((completed_facts entry run).1 ▸ h), run.1.memory⟩

private theorem termination : requirements.termination := by
  intro authority s entry
  obtain ⟨t, run, _⟩ := completed entry
  exact ⟨t, callTrace s, run, call_length s, fun _ _ other => complete_unique other run⟩

private theorem concurrency : requirements.concurrency := by
  constructor
  · intro authority s t trace writes entry run peer ev member
    have data := ((memory_safety authority s t trace entry run).1 ev member).2
    refine ⟨?_, ?_⟩
    · intro site present pc j hj h
      exact peer _ h (.inl (site_grant entry present pc j hj).1)
    · intro addr width observed j hj h
      obtain ⟨_, region, regionEq, access⟩ := data addr width observed
      have inside := (access j hj).1
      rcases regionEq with rfl | rfl | rfl
      · exact peer _ h (.inr (.inl inside))
      · exact peer _ h (.inr (.inr (.inl inside)))
      · exact peer _ h (.inr (.inr (.inr inside)))
  · intro authority s other t trace entry stable run
    obtain ⟨entry', same⟩ := transfer_entry entry stable
    obtain ⟨t', run', _, value'⟩ := completed entry'
    obtain ⟨traceEq, _, value⟩ := completed_facts entry run
    rw [traceEq, ← trace_public same]
    exact ⟨t', run', value'.trans ((congrArg (BitVec.ofNat 64) (value_public same)).trans value.symm),
      run'.1.memory⟩

private theorem public_trace : requirements.publicTrace := by
  intro leftAuth rightAuth a b af bf ta tb ea eb same ha hb
  rw [(completed_facts ea ha).1, (completed_facts eb hb).1, trace_public same]

private theorem disclosure : requirements.disclosure := by
  intro leftAuth rightAuth a b af bf ta tb ea eb same ha hb
  obtain ⟨_, stackA, valueA⟩ := completed_facts ea ha
  obtain ⟨_, stackB, valueB⟩ := completed_facts eb hb
  rw [valueA, valueB, value_public same, ha.2.1, hb.2.1, stackA, stackB, same.2.2.2.1]
  exact ⟨rfl, same.2.2.2.2.1, rfl, public_trace leftAuth rightAuth a b af bf ta tb ea eb same ha hb⟩

private theorem timing : requirements.timing := by
  intro latency leftAuth rightAuth a b af bf ta tb ea eb same ha hb
  rw [public_trace leftAuth rightAuth a b af bf ta tb ea eb same ha hb]

private theorem effects : requirements.effects := by
  refine ⟨?_, ?_, ?_⟩
  · intro i member
    simp [instructions] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | rfl
  · intro _ _ _ run
    exact run.memory
  · intro _ _ _ run
    exact run.1.frame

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

end Discv5.LogDistance.X86_64

theorem X86_64.discv5_log_distance.equal : Discv5.LogDistance.X86_64.EqualStatement :=
  Discv5.LogDistance.X86_64.verified
