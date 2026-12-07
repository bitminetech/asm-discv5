import Requirements.Discv5ENRTextDecodeARM64
import Proofs.Discv5ENRTextDecodeARM64Finish

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

private theorem replay_unique {base stop : Address} {s a b : State} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (ar : a.pc = stop) (br : b.pc = stop)
    (ax : ∀ ev ∈ xs, ev.pc ≠ stop) (bx : ∀ ev ∈ ys, ev.pc ≠ stop) : a = b ∧ xs = ys := by
  induction left generalizing b ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (bx _ List.mem_cons_self ar)
  | next i live fetch member step frame memory rest ih =>
    cases right with
    | done => exact False.elim (ax _ List.mem_cons_self br)
    | next j _ fetch' _ step' _ _ rest' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      cases step.symm.trans step'
      obtain ⟨rfl,rfl⟩ := ih rest' ar br
        (fun e h => ax e (List.mem_cons_of_mem _ h)) (fun e h => bx e (List.mem_cons_of_mem _ h))
      exact ⟨rfl,rfl⟩

private theorem first_return {base stop : Address} {s t : State} {ts : List Access}
    (run : Retires base s ts t) (inside : ∀ ev ∈ ts, ev.pc ≠ stop) :
    StepsUntil (program base) (fun u => u.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next inst live fetch _ step _ _ tail ih =>
    refine .step (inside _ List.mem_cons_self) ?_ (ih (fun ev h => inside ev (List.mem_cons_of_mem _ h)))
    rw [← step]
    exact .exec live fetch

private theorem noHooks (base addr : Address) : (program base).externAt? addr = none := rfl

private theorem step_deterministic (base : Address) {s a b : State}
    (left : Step (program base) s a) (right : Step (program base) s b) : a = b := by
  cases left <;> cases right <;> simp_all [noHooks]

private theorem first_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b) (ar : a.pc = stop) (br : b.pc = stop) :
    a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      cases step_deterministic base first second
      exact ih rest ar br

private theorem validation_class_length (base : Address) (c : BitVec 8) :
    (validationClassTrace base c).length ≤ 14 := by
  unfold validationClassTrace plainTrace
  repeat' split
  all_goals simp [List.length_append] <;> omega

private theorem validation_length (base src : Address) (bytes : List (BitVec 8)) :
    (validationTrace base src bytes).length ≤ 2 + 20 * bytes.length := by
  induction bytes generalizing src with
  | nil => simp [validationTrace,plainTrace]
  | cons b bs ih =>
    have size := validation_class_length base b
    have tail := ih (src+1#64)
    unfold validationTrace
    by_cases valid : (alphabet b).isSome <;> simp [plainTrace, valid] <;> omega

private theorem decode_class_length (base : Address) (c : BitVec 8) :
    (decodingClassTrace base c).length ≤ 18 := by
  unfold decodingClassTrace plainTrace
  repeat' split
  all_goals simp [List.length_append] <;> omega

private theorem round_length (base src dst : Address) (b : BitVec 8) (a : Address) (held : Nat) :
    (roundTrace base src dst b a held).length ≤ 30 := by
  have size := decode_class_length base b
  unfold roundTrace
  split <;> simp [plainTrace,List.length_append] <;> omega

private theorem emit_length (base src dst a : Address) (held : Nat) (bytes : List (BitVec 8))
    (digits : List (BitVec 6)) : (emitTrace base src dst a held bytes digits).length ≤ 1 + 30 * bytes.length := by
  induction bytes generalizing src dst a held digits with
  | nil => simp [emitTrace]
  | cons c bytes ih =>
    cases digits with
    | nil => simp [emitTrace]
    | cons digit digits =>
      have size := round_length base src dst c (push a digit) held
      simp only [emitTrace]
      by_cases short : held + 6 < 8
      · rw [if_pos short]
        have tail := ih (src+1#64) dst (push a digit) (held+6) digits
        simp only [List.length_append, List.length_cons]
        omega
      · rw [if_neg short]
        have tail := ih (src+1#64) (dst+1#64) (push a digit) (held+6-8) digits
        simp only [List.length_append, List.length_cons]
        omega

private theorem entry_length (s : State) : (entryTrace s).length ≤ 19 := by
  unfold entryTrace plainTrace
  repeat' split
  all_goals simp [List.length_append] <;> omega

private theorem capacity_length (s : State) : (capacityTrace s).length ≤ 13 := by
  unfold capacityTrace plainTrace
  repeat' split
  all_goals simp [List.length_append] <;> omega

private theorem pad_length (s : State) :
    (padTrace s.pc s.mem (bodyStart s) (bodyCount s)).length ≤ 19 := by
  have classes (byte : BitVec 8) : (padClassificationTrace s.pc byte).length ≤ 9 := by
    unfold padClassificationTrace plainTrace
    repeat' split
    all_goals simp [List.length_append] <;> omega
  have masks (byte : BitVec 8) (short : Bool) : (padMaskTrace s.pc byte short).length ≤ 4 := by
    unfold padMaskTrace plainTrace
    cases short <;> simp only [Bool.false_eq_true, if_false, if_true]
    all_goals
      repeat' split
      all_goals simp [List.length_append] <;> omega
  unfold padTrace
  by_cases full : bodyCount s % 4 < 2
  · simp [full]
  · have c := classes (s.mem.read8 (tailAddress (bodyStart s) (bodyCount s)))
    have m := masks (s.mem.read8 (tailAddress (bodyStart s) (bodyCount s))) (decide (bodyCount s % 2 = 0))
    simp only [if_neg full, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem trace_length (s : State) : (trace s).length ≤ 80 + 50 * (count s).toNat := by
  have entry := entry_length s
  have val := validation_length s.pc (bodyStart s) (bodyBytes s)
  have cap := capacity_length s
  have pad := pad_length s
  have len := Discv5.Copy.ARM64.readBytes_length s.mem (bodyStart s) (bodyCount s)
  change (bodyBytes s).length = bodyCount s at len
  unfold trace
  split
  · cases m : (bodyBytes s).mapM alphabet with
    | none =>
      simp only [m,List.length_append,List.length_cons,List.length_nil]
      unfold bodyCount at len
      omega
    | some digits =>
      have em := emit_length s.pc (bodyStart s) (record s+24#64) 0 0 (bodyBytes s) digits
      simp only []
      split
      · split <;> simp only [List.length_append,recordTrace,List.length_cons,List.length_nil] <;>
          unfold bodyCount at len <;> omega
      · simp only [List.length_append,List.length_cons,List.length_nil]
        unfold bodyCount at len
        omega
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega

private theorem code_at {s : State} (entry : Entry s) (off : Nat) (fit : off + 4 ≤ 416) :
    Span (code s) (s.pc + BitVec.ofNat 64 off) 4 := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_member entry.codeExtent (by change off+j < 416; omega)

private theorem plain_at {s : State} (entry : Entry s) (off : Nat) (fit : off + 4 ≤ 416) :
    Granted s (plain s.pc off) := by
  refine ⟨code_at entry off fit, ?_, ?_⟩
  · intro a w eq
    contradiction
  · intro a w b eq
    contradiction

private theorem reads_at {s : State} (entry : Entry s) (off : Nat) (fit : off + 4 ≤ 416)
    {a : Address} {n : Nat} (grant : Span (textRegion s) a n ∨ Span (recordRegion s) a n) :
    Granted s (read s.pc off a n) := by
  refine ⟨code_at entry off fit, ?_, ?_⟩
  · intro addr width eq
    change some (a,n) = some (addr,width) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact grant
  · intro a w b eq
    contradiction

private theorem writes_at {s : State} (entry : Entry s) (off : Nat) (fit : off + 4 ≤ 416)
    {a : Address} {n : Nat} (value : Address) (grant : Span (recordRegion s) a n) :
    Granted s (write s.pc off a n value) := by
  refine ⟨code_at entry off fit, ?_, ?_⟩
  · intro a w eq
    contradiction
  · intro addr width written eq
    change some (a,n,value) = some (addr,width,written) at eq
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact grant

private theorem plain_list {s : State} (entry : Entry s) {offsets : List Nat}
    (range : ∀ i ∈ offsets, i + 4 ≤ 416) {ev : Access} (seen : ev ∈ plainTrace s.pc offsets) :
    Granted s ev := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp seen
  exact plain_at entry i (range i hi)

private theorem read_meta {s : State} (entry : Entry s) {off width : Nat} (inside : off + width ≤ 24) :
    Span (textRegion s) (text s + BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ⟨o,c⟩ := entry.layout
  exact region_member entry.inputExtent (by change _ < (textSize s).toNat; omega)

private theorem text_prefix_span {s : State} (entry : Entry s) (large : ¬(count s).toNat < 4) :
    Span (textRegion s) (textStart s) 4 :=
  fun j hj => textBody_span entry j (by omega)

private theorem valid_class_grant {s : State} (entry : Entry s) (b : BitVec 8)
    {ev : Access} (seen : ev ∈ validationClassTrace s.pc b) : Granted s ev := by
  unfold validationClassTrace at seen
  rcases List.mem_append.mp seen with here | seen0
  · exact plain_list entry (by decide) here
  split at seen0
  · contradiction
  rcases List.mem_append.mp seen0 with here | seen1
  · exact plain_list entry (by decide) here
  split at seen1
  · contradiction
  rcases List.mem_append.mp seen1 with here | seen2
  · exact plain_list entry (by decide) here
  split at seen2
  · contradiction
  rcases List.mem_append.mp seen2 with here | seen3
  · exact plain_list entry (by decide) here
  split at seen3
  · contradiction
  rcases List.mem_append.mp seen3 with here | seen4
  · exact plain_list entry (by decide) here
  split at seen4
  · contradiction
  obtain rfl := List.mem_singleton.mp seen4
  exact plain_at entry 144 (by decide)

private theorem validation_grant {s : State} (entry : Entry s) (src : Address) (bytes : List (BitVec 8))
    (bound : Span (textRegion s) src bytes.length) {ev : Access} (seen : ev ∈ validationTrace s.pc src bytes) :
    Granted s ev := by
  induction bytes generalizing src with
  | nil => exact plain_list entry (by decide) seen
  | cons b bs ih =>
    unfold validationTrace at seen
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with ((front | rfl | rfl) | classify) | loop
    · exact plain_list entry (by decide) front
    · exact reads_at entry 84 (by decide) (.inl fun i hi => bound i (by simp at hi ⊢; omega))
    · exact plain_at entry 88 (by decide)
    · exact valid_class_grant entry b classify
    · split at loop
      · exact ih (src+1#64) (span_suffix bound) loop
      · contradiction

private theorem convert_class_grant {s : State} (entry : Entry s) (b : BitVec 8)
    {ev : Access} (seen : ev ∈ decodingClassTrace s.pc b) : Granted s ev := by
  unfold decodingClassTrace at seen
  rcases List.mem_append.mp seen with here | seen0
  · exact plain_list entry (by decide) here
  split at seen0
  · contradiction
  rcases List.mem_append.mp seen0 with here | seen1
  · exact plain_list entry (by decide) here
  split at seen1
  · contradiction
  rcases List.mem_append.mp seen1 with here | seen2
  · exact plain_list entry (by decide) here
  split at seen2
  · contradiction
  rcases List.mem_append.mp seen2 with here | seen3
  · exact plain_list entry (by decide) here
  split at seen3
  · contradiction
  exact plain_list entry (by decide) seen3

private theorem round_grant {s : State} (entry : Entry s) {src dst : Address} (b : BitVec 8)
    (acc : Address) (held : Nat) (input : Span (textRegion s) src 1)
    (output : 8 ≤ held+6 → Span (recordRegion s) dst 1)
    {ev : Access} (seen : ev ∈ roundTrace s.pc src dst b acc held) : Granted s ev := by
  unfold roundTrace at seen
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with (((rfl | rfl | rfl) | classify) | mid) | ends
  · exact plain_at entry 200 (by decide)
  · exact reads_at entry 204 (by decide) (.inl input)
  · exact plain_at entry 208 (by decide)
  · exact convert_class_grant entry b classify
  · exact plain_list entry (by decide) mid
  · split at ends
    · contradiction
    · rename_i large
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ends
      rcases ends with lead | rfl | rfl
      · exact plain_list entry (by decide) lead
      · exact writes_at entry 304 (by decide) _ (output (Nat.le_of_not_gt large))
      · exact plain_at entry 308 (by decide)

private theorem emit_grant {s : State} (entry : Entry s) (src dst acc : Address) (held : Nat)
    (chars : List (BitVec 8)) (sextets : List (BitVec 6))
    (input : Span (textRegion s) src chars.length)
    (output : Span (recordRegion s) dst (stream acc held sextets).length)
    {ev : Access} (seen : ev ∈ emitTrace s.pc src dst acc held chars sextets) : Granted s ev := by
  induction chars generalizing src dst acc held sextets with
  | nil =>
    obtain rfl := List.mem_singleton.mp seen
    exact plain_at entry 200 (by decide)
  | cons c chars ih =>
    cases sextets with
    | nil =>
      obtain rfl := List.mem_singleton.mp seen
      exact plain_at entry 200 (by decide)
    | cons d rest =>
      unfold emitTrace at seen
      rcases List.mem_append.mp seen with now | later
      · apply round_grant entry c _ held ?_ ?_ now
        · intro j hj
          exact input j (by simp; omega)
        · intro wide j hj
          apply output j
          simp only [stream,if_neg (Nat.not_lt_of_ge wide),List.length_cons]
          omega
      · by_cases short : held + 6 < 8
        · rw [if_pos short] at later
          exact ih _ _ _ _ rest (span_suffix input) (by simpa only [stream,if_pos short] using output) later
        · rw [if_neg short] at later
          have writes : Span (recordRegion s) dst ((stream (push acc d) (held+6-8) rest).length+1) := by
            simpa only [stream,if_neg short,List.length_cons] using output
          exact ih _ _ _ _ rest (span_suffix input) (span_suffix writes) later

private theorem entry_grant {s : State} (entry : Entry s) {ev : Access} (seen : ev ∈ entryTrace s) :
    Granted s ev := by
  unfold entryTrace at seen
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with (((before | rfl) | tested) | later)
  · exact plain_list entry (by decide) before
  · exact reads_at entry 8 (by decide) (.inl (read_meta entry (by decide : 16+8 ≤ 24)))
  · exact plain_list entry (by decide) tested
  split at later
  · contradiction
  · rename_i large
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at later
    rcases later with ((rfl | rfl | rfl) | prefixEvents) | tail
    · exact reads_at entry 20 (by decide) (.inl (read_meta entry (by decide : 8+8 ≤ 24)))
    · exact plain_at entry 24 (by decide)
    · exact reads_at entry 28 (by decide) (.inl (text_prefix_span entry large))
    · exact plain_list entry (by decide) prefixEvents
    · split at tail
      · rcases List.mem_append.mp tail with rem | tail
        · exact plain_list entry (by decide) rem
        split at tail
        · contradiction
        · obtain rfl := List.mem_singleton.mp tail
          exact plain_at entry 72 (by decide)
      · contradiction

private theorem capacity_grant {s : State} (entry : Entry s) {ev : Access} (seen : ev ∈ capacityTrace s) :
    Granted s ev := by
  unfold capacityTrace at seen
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with (((before | rfl) | sub) | later)
  · exact plain_list entry (by decide) before
  · apply reads_at entry 164 (by decide)
    right
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      output_span entry (off := 0) (width := 8) (by change _ ≤ max 24 (size s).toNat; omega)
  · exact plain_list entry (by decide) sub
  split at later
  · contradiction
  · rcases List.mem_append.mp later with enough | more
    · exact plain_list entry (by decide) enough
    split at more
    · exact plain_list entry (by decide) more
    · contradiction

private theorem finish_grant {s : State} (entry : Entry s) (n : Nat) {ev : Access} (seen : ev ∈ recordTrace s n) :
    Granted s ev := by
  simp only [recordTrace,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain_at entry 312 (by decide)
  · exact writes_at entry 316 (by decide) _ (output_span entry (off:=8) (width:=8) (by change _ ≤ max 24 (size s).toNat; omega))
  · exact plain_at entry 320 (by decide)
  · exact plain_at entry 324 (by decide)
  · exact writes_at entry 328 (by decide) _ (output_span entry (off:=16) (width:=8) (by change _ ≤ max 24 (size s).toNat; omega))
  · exact plain_at entry 332 (by decide)
  · exact plain_at entry 336 (by decide)

private theorem payload_grant {s : State} (entry : Entry s) (digits : List (BitVec 6))
    (parsed : (bodyBytes s).mapM alphabet = some digits) (roomEnough : room s) :
    Span (recordRegion s) (record s+24#64) (groups digits).length := by
  apply output_span entry (off := 24)
  rw [groups_length, map_alphabet_length parsed]
  have len : (bodyBytes s).length = bodyCount s := Discv5.Copy.ARM64.readBytes_length _ _ _
  rw [len]
  exact Nat.le_trans roomEnough (Nat.le_max_right _ _)

private theorem pad_class_grant {s : State} (entry : Entry s) {byte : BitVec 8} {ev : Access}
    (seen : ev ∈ padClassificationTrace s.pc byte) : Granted s ev := by
  unfold padClassificationTrace at seen
  rcases List.mem_append.mp seen with first | rest
  · exact plain_list entry (by decide) first
  split at rest
  · contradiction
  · rcases List.mem_append.mp rest with middle | last
    · exact plain_list entry (by decide) middle
    · split at last
      · contradiction
      · exact plain_list entry (by decide) last

private theorem pad_mask_grant {s : State} (entry : Entry s) {byte : BitVec 8} {short : Bool}
    {ev : Access} (seen : ev ∈ padMaskTrace s.pc byte short) : Granted s ev := by
  unfold padMaskTrace at seen
  split at seen
  · contradiction
  · rcases List.mem_append.mp seen with prefixSteps | jump
    · rcases List.mem_append.mp prefixSteps with first | masks
      · obtain rfl := List.mem_singleton.mp first
        exact plain_at entry 388 (by decide)
      · cases short
        · exact plain_list entry (by decide) masks
        · exact plain_list entry (by decide) masks
    · cases short
      · change ev ∈ (if (padRank byte &&& 3#32) = 0#32 then [plain s.pc 412] else []) at jump
        split at jump
        · obtain rfl := List.mem_singleton.mp jump
          exact plain_at entry 412 (by decide)
        · contradiction
      · change ev ∈ (if (padRank byte &&& 15#32) = 0#32 then [plain s.pc 400] else []) at jump
        split at jump
        · obtain rfl := List.mem_singleton.mp jump
          exact plain_at entry 400 (by decide)
        · contradiction

private theorem pad_grant {s : State} (entry : Entry s) (header : headerGood s) {ev : Access}
    (seen : ev ∈ padTrace s.pc s.mem (bodyStart s) (bodyCount s)) : Granted s ev := by
  unfold padTrace at seen
  rcases List.mem_append.mp seen with start | rest
  · obtain rfl := List.mem_singleton.mp start
    exact plain_at entry 340 (by decide)
  split at rest
  · contradiction
  · rename_i noFull
    rcases List.mem_append.mp rest with prefixSteps | mask
    · rcases List.mem_append.mp prefixSteps with access | classified
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at access
        rcases access with rfl | rfl
        · exact plain_at entry 344 (by decide)
        · refine reads_at entry 348 (by decide) (Or.inl ?_)
          intro j hj
          have hz : j = 0 := by omega
          subst j
          simpa [tailAddress] using body_span entry header (bodyCount s - 1) (by omega)
      · exact pad_class_grant entry classified
    · exact pad_mask_grant entry mask

private theorem all_granted {s : State} (entry : Entry s) {ev : Access} (seen : ev ∈ trace s) :
    Granted s ev := by
  unfold trace at seen
  rcases List.mem_append.mp seen with before | later
  · exact entry_grant entry before
  split at later
  · rename_i header
    rcases List.mem_append.mp later with check | later
    · have span : Span (textRegion s) (bodyStart s) (bodyBytes s).length := by
        simpa only [bodyBytes, Discv5.Copy.ARM64.readBytes_length] using body_span entry header
      exact validation_grant entry _ _ span check
    split at later
    · obtain rfl := List.mem_singleton.mp later
      exact plain_at entry 336 (by decide)
    · rename_i digits parsed
      rcases List.mem_append.mp later with pad | later
      · exact pad_grant entry header pad
      split at later
      · rcases List.mem_append.mp later with capacity | later
        · exact capacity_grant entry capacity
        split at later
        · rename_i enough
          rcases List.mem_append.mp later with body | done
          · apply emit_grant entry _ _ _ _ _ _ ?_ ?_ body
            · simpa only [bodyBytes, Discv5.Copy.ARM64.readBytes_length] using body_span entry header
            · rw [stream_groups]
              exact payload_grant entry _ parsed enough
          · exact finish_grant entry _ done
        · obtain rfl := List.mem_singleton.mp later
          exact plain_at entry 336 (by decide)
      · obtain rfl := List.mem_singleton.mp later
        exact plain_at entry 336 (by decide)
  · obtain rfl := List.mem_singleton.mp later
    exact plain_at entry 336 (by decide)

private theorem completed {s : State} (entry : Entry s) :
    ∃ t, Completed s t (trace s) ∧ t.readReg64 .x0 = (result s).status ∧ t.mem = returnedMemory s := by
  obtain ⟨t, run, returned, status, mem⟩ := replay entry
  refine ⟨t,⟨run,returned,?_⟩,status,mem⟩
  intro ev seen eq
  have inside := (all_granted entry seen).1 0 (by decide)
  apply entry.linkOutside
  simpa [eq] using inside

private theorem replay_facts {s t : State} {ts : List Access}
    (entry : Entry s) (run : Completed s t ts) :
    ts = trace s ∧ t.readReg64 .x0 = (result s).status ∧ t.mem = returnedMemory s := by
  obtain ⟨_, expected, value, mem⟩ := completed entry
  obtain ⟨rfl,rfl⟩ := replay_unique run.1 expected.1 run.2.1 expected.2.1 run.2.2 expected.2.2
  exact ⟨rfl,value,mem⟩

private theorem span_outside {s : State} {a addr : Address} {n : Nat} (len : Span (recordRegion s) addr n)
    (outside : ¬InOutput s a) : ¬Discv5.Zero.ARM64.Within addr n a := by
  rintro ⟨j,hj,rfl⟩
  exact outside (len j hj)

private theorem returned_output {s : State} (entry : Entry s) (a : Address) (outside : ¬InOutput s a) :
    (returnedMemory s).cells a = s.mem.cells a := by
  unfold returnedMemory
  cases eq : result s with
  | invalidText | smallBuffer => rfl
  | decoded bytes =>
    have input : Span (recordRegion s) (record s+24#64) bytes.length := by
      rw [outcome] at eq
      split at eq
      · split at eq
        · contradiction
        · rename_i digits good
          split at eq
          · split at eq
            · cases eq
              exact payload_grant entry _ good ‹_›
            · contradiction
          · contradiction
      · contradiction
    change (((s.mem.writeBytes (record s+24#64) bytes).write64 (record s+8#64) 24)
      |>.write64 (record s+16#64) (BitVec.ofNat 64 bytes.length)).cells a = _
    rw [word_as_bytes, Discv5.Copy.ARM64.writeBytes_outside _ _ _ _
      (span_outside (output_span entry (off:=16) (width:=8) (by change _ ≤ max 24 (size s).toNat; omega)) outside),
      word_as_bytes, Discv5.Copy.ARM64.writeBytes_outside _ _ _ _
      (span_outside (output_span entry (off:=8) (width:=8) (by change _ ≤ max 24 (size s).toNat; omega)) outside)]
    exact Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ (span_outside input outside)

private theorem returned_perm (s : State) (a : Address) : (returnedMemory s).perm a = s.mem.perm a := by
  unfold returnedMemory
  split
  · rw [word_as_bytes,Discv5.Copy.ARM64.writeBytes_perm,word_as_bytes,
      Discv5.Copy.ARM64.writeBytes_perm,Discv5.Copy.ARM64.writeBytes_perm]
  · rfl

private theorem body_drop (s : State) (large : 4 ≤ (count s).toNat) :
    bodyBytes s = (inputBytes s).drop 4 := by
  have splitCount : (count s).toNat = 4 + bodyCount s := by unfold bodyCount; omega
  change Discv5.Copy.ARM64.readBytes s.mem (bodyStart s) (bodyCount s) =
    (Discv5.Copy.ARM64.readBytes s.mem (textStart s) (count s).toNat).drop 4
  conv => rhs; rw [splitCount,Discv5.Copy.ARM64.readBytes_append]
  rw [List.drop_append_of_le_length (by rw [Discv5.Copy.ARM64.readBytes_length]; decide)]
  rw [List.drop_eq_nil_of_le (by rw [Discv5.Copy.ARM64.readBytes_length]; decide)]
  rfl

private theorem prefix_take (s : State) (large : 4 ≤ (count s).toNat) :
    prefixGood s ↔ (inputBytes s).take 4 = [101#8,110#8,114#8,58#8] := by
  have splitCount : (count s).toNat = 4 + bodyCount s := by unfold bodyCount; omega
  have split := Discv5.Copy.ARM64.readBytes_append s.mem (textStart s) 4 (bodyCount s)
  rw [← splitCount] at split
  change prefixGood s ↔ (Discv5.Copy.ARM64.readBytes s.mem (textStart s) (count s).toNat).take 4 = _
  rw [split,List.take_append_of_le_length (by simp [Discv5.Copy.ARM64.readBytes_length])]
  have length : (Discv5.Copy.ARM64.readBytes s.mem (textStart s) 4).length = 4 :=
    Discv5.Copy.ARM64.readBytes_length _ _ _
  rw [List.take_of_length_le (by omega)]
  change prefixGood s ↔ [s.mem.read8 (textStart s), s.mem.read8 (textStart s + 1#64),
    s.mem.read8 (textStart s + 1#64 + 1#64), s.mem.read8 (textStart s + 1#64 + 1#64 + 1#64)] = _
  rw [show textStart s + 1#64 + 1#64 = textStart s + 2#64 from off_add _ 1 1,
    show textStart s + 2#64 + 1#64 = textStart s + 3#64 from off_add _ 2 1]
  simp only [List.cons.injEq,and_true]
  exact prefix_matches s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem trace_public {a b : State} (same : SamePublic a b) : trace a = trace b := by
  obtain ⟨pc,_,_,ta,ra,off,len,size,input⟩ := same
  have addresses : textStart a = textStart b := by unfold textStart; rw [ta,off]
  have bodies : bodyStart a = bodyStart b := by unfold bodyStart; rw [addresses]
  have lengths : bodyCount a = bodyCount b := by unfold bodyCount; rw [len]
  by_cases short : (count a).toNat < 4
  · have shortB := len ▸ short
    have notA : ¬headerGood a := fun h => (Nat.not_lt_of_ge h.1) short
    have notB : ¬headerGood b := fun h => (Nat.not_lt_of_ge h.1) shortB
    simp only [trace,entryTrace,if_pos short,if_pos shortB,if_neg notA,if_neg notB,pc,ta]
  · have shortB := len ▸ short
    have pfx : prefixGood a = prefixGood b := propext (by
      rw [prefix_take a (Nat.le_of_not_gt short),prefix_take b (Nat.le_of_not_gt shortB),input])
    have data : bodyBytes a = bodyBytes b := by
      rw [body_drop a (Nat.le_of_not_gt short),body_drop b (Nat.le_of_not_gt shortB),input]
    have header : headerGood a = headerGood b := by simp only [headerGood,len,lengths,pfx]
    have enough : room a = room b := by unfold room; rw [lengths,size]
    have sameLast (positive : 0 < bodyCount b) :
        a.mem.read8 (tailAddress (bodyStart b) (bodyCount b)) =
          b.mem.read8 (tailAddress (bodyStart b) (bodyCount b)) := by
      apply Option.some.inj
      rw [← bodies, ← lengths]
      rw [← last_body_byte a (by omega)]
      rw [data, last_body_byte b positive, bodies, lengths]
    have samePadTrace : padTrace a.pc a.mem (bodyStart a) (bodyCount a) =
        padTrace b.pc b.mem (bodyStart b) (bodyCount b) := by
      unfold padTrace
      rw [pc, bodies, lengths]
      by_cases full : bodyCount b % 4 < 2
      · simp [full]
      · simp [full, sameLast (by omega)]
    have samePad : padAllows a.mem (bodyStart a) (bodyCount a) =
        padAllows b.mem (bodyStart b) (bodyCount b) := by
      unfold padAllows
      rw [bodies, lengths]
      by_cases full : bodyCount b % 4 < 2
      · simp [full]
      · simp [full, sameLast (by omega)]
    unfold trace
    simp only [samePadTrace, samePad]
    simp only [header, entryTrace, capacityTrace, recordTrace, pc, ta, ra, lengths, len, size,
      data, addresses, bodies, pfx, enough]

private theorem trace_eq_for_public {a b af bf : State} {ta tb : List Access}
    (ea : Entry a) (eb : Entry b) (same : SamePublic a b)
    (ca : Completed a af ta) (cb : Completed b bf tb) : ta = tb := by
  rw [(replay_facts ea ca).1,(replay_facts eb cb).1]
  exact trace_public same

set_option maxRecDepth 8000 in
private theorem leaf : ∀ i ∈ instructions, LeafInstruction i := by
  intro i inside
  simp only [instructions,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact True.intro

theorem verified : EqualStatement where
  reference := by
    intro s t ts entry done
    exact (replay_facts entry done).2
  abi := by
    intro s t ts entry done
    have preserve := done.1.preserves
    exact ⟨done.2.1,preserve.stack,preserve.running entry.running,preserve⟩
  memorySafety := by
    intro s t ts entry done
    have ⟨same, _, mem⟩ := replay_facts entry done
    refine ⟨?_,fun a outside => mem ▸ returned_output entry a outside,fun a => mem ▸ returned_perm s a⟩
    rw [same]
    exact fun _ h => all_granted entry h
  termination := by
    intro s entry
    obtain ⟨t, done, _, _⟩ := completed entry
    have steps := first_return done.1 done.2.2
    exact ⟨t,trace s,done,trace_length s,steps,fun _ other returned => first_unique other steps returned done.2.1⟩
  concurrency := by
    intro s t ts writes entry done allowed ev seen
    have grant := all_granted entry ((replay_facts entry done).1 ▸ seen)
    refine ⟨?_,?_,?_⟩
    · intro j small w member same
      exact (allowed _ member).1 (same ▸ grant.1 j small)
    · intro addr n read j small w member same
      rcases grant.2.1 addr n read with input | output
      · exact (allowed _ member).2.1 (same ▸ input j small)
      · exact (allowed _ member).2.2 (same ▸ output j small)
    · intro addr n value wrote j small w member same
      exact (allowed _ member).2.2 (same ▸ grant.2.2 addr n value wrote j small)
  publicTrace := by
    intro a b af bf ta tb ea eb same ca cb
    exact trace_eq_for_public ea eb same ca cb
  disclosure := by
    intro a b af bf ta tb ea eb same ca cb
    have resultEq : result a = result b := by simp only [result,same.2.2.2.2.2.2.2.1,same.2.2.2.2.2.2.2.2]
    refine ⟨trace_eq_for_public ea eb same ca cb,?_,?_,resultEq⟩
    · rw [ca.2.1,cb.2.1,same.2.2.1]
    · rw [(replay_facts ea ca).2.1,(replay_facts eb cb).2.1,resultEq]
  timing := by
    intro cost a b af bf ta tb ea eb same ca cb
    rw [trace_eq_for_public ea eb same ca cb]
  effects := ⟨leaf,fun _ _ _ run => run.preserves⟩

end Discv5.ENRTextDecode.ARM64

theorem ARM64.discv5_enr_text_decode.equal : Discv5.ENRTextDecode.ARM64.EqualStatement :=
  Discv5.ENRTextDecode.ARM64.verified
