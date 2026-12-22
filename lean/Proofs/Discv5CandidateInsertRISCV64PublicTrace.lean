import Proofs.Discv5CandidateInsertRISCV64Baseline

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement push_sp view savedGpr)
open Discv5.CandidateFind.RISCV64 (lowProduct scale_product)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

set_option linter.unusedSimpArgs false

def spillsTrace (p : Placement) (s : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => [observation s base 0]
  | n + 1, fits => spillsTrace p s base n (by omega) ++
      [observation (pushState p s base n) base ⟨n + 1, by omega⟩]

theorem spills_trace_run {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    Replay base (link s) s (spillsTrace p s base n fits) (pushState p s base n) := by
  induction n with
  | zero => exact allocate_stack entry
  | succ n ih =>
    simpa [spillsTrace] using (ih (by omega)).append (spill_one entry n (by omega))

theorem spill_event_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (n : Nat) (fits : n < 13) :
    observation (pushState p s base n) base ⟨n + 1, by omega⟩ =
    observation (pushState q t base n) base ⟨n + 1, by omega⟩ := by
  have op := (spill_opcode n fits ⟨n + 1, by omega⟩ rfl).2.2
  have left := push_sp p s base n
  have right := push_sp q t base n
  unfold observation observe
  rw [op]
  simp [baseRegister, left, right, Discv5.Bucket.RISCV64.stack]
  exact pub.stack

theorem spills_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (n : Nat) (fits : n ≤ 13) :
    spillsTrace p s base n fits = spillsTrace q t base n fits := by
  induction n with
  | zero => simp [spillsTrace, observation, observe, siteAt, sites]
  | succ n ih =>
    simp only [spillsTrace]
    rw [ih (by omega), spill_event_public pub n (by omega)]


/-- The register-only setup instructions reveal only their linked sites. -/
theorem setup_register_event_public (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The setup load exposes the context address and no register contents. -/
theorem setup_context_event_public (s t : Machine) (base : Address)
    (contextReg : s.regs.get? .x26 = t.regs.get? .x26) :
    observation s base 17 = observation t base 17 := by
  change Access.mk _ _ (some ((s.regs.get? .x26).getD 0 + (8#12).signExtend 64, 8)) none =
    Access.mk _ _ (some ((t.regs.get? .x26).getD 0 + (8#12).signExtend 64, 8)) none
  rw [contextReg]


theorem spills_trace_length (p : Placement) (s : Machine) (base : Address)
    (n : Nat) (fits : n ≤ 13) : (spillsTrace p s base n fits).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spillsTrace, ih (by omega)]

/-- Every completed execution starts with the canonical public save trace. -/
theorem completed_spills_prefix {p : Placement} {s final : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Completed base s final trace) :
    ∃ suffix, trace = spillsTrace p s base 13 (by decide) ++ suffix ∧
      Replay base (link s) (pushState p s base 13) suffix final :=
  replay_trace_prefix entry run.1 run.2 (spills_trace_run entry 13 (by decide))

/-- Two completed executions with the same public inputs share that prefix. -/
theorem completed_public_spills_prefix {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    ∃ common suffix suffix', common.length = 14 ∧ trace = common ++ suffix ∧ otherTrace = common ++ suffix' := by
  obtain ⟨suffix, shape, _⟩ := completed_spills_prefix first left
  obtain ⟨suffix', shape', _⟩ := completed_spills_prefix second right
  refine ⟨spillsTrace p s base 13 (by decide), suffix, suffix', ?_, shape, ?_⟩
  · exact spills_trace_length p s base 13 (by decide)
  · rw [spills_trace_public pub]
    exact shape'


/-- Public shape of the setup after saving registers and before the first call. -/
def setupTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 14, observation s base 15, observation s base 16,
   ⟨sitePC base 17, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 17) (siteAt 17).encoding,
     some (context s, 8), none⟩,
   observation s base 18, observation s base 19, observation s base 20]

theorem setup_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) : setupTrace s base = setupTrace t base := by
  unfold setupTrace
  rw [setup_register_event_public s t base 14 (by decide),
    setup_register_event_public s t base 15 (by decide),
    setup_register_event_public s t base 16 (by decide),
    setup_register_event_public s t base 18 (by decide),
    setup_register_event_public s t base 19 (by decide),
    setup_register_event_public s t base 20 (by decide), pub.context]


private theorem pushed_input_public (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    simp only [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState, Discv5.Bucket.RISCV64.pushState, read_put_other _ _ _ _ pc,
      Discv5.Bucket.RISCV64.word_regs, read_put_other _ _ _ _ next]
    exact ih

/-- The public setup trace is fetched and retired before the first call. -/
theorem setup_trace_run {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, Replay base (link s) s (spillsTrace p s base 13 (by decide) ++ setupTrace s base) t ∧
      Cursor p s base 21 t ∧ t.regs.get? .x9 = some (lookup s) ∧
      t.regs.get? .x18 = some (node s) ∧ t.regs.get? .x10 = some (localId p s) ∧
      t.regs.get? .x11 = some (node s) ∧ t.regs.get? .x12 = some 32 ∧
      t.mem = (spillMemory p s 13).mem ∧ (∀ i < 13, ∃ value, savedGpr t i = some value) := by
  have start := spills_trace_run entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide), Discv5.Bucket.RISCV64.push_pc p s base 13, Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (scratch s) :=
    (pushed_input_public p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.contextReg
  have reg11 : u.regs.get? .x11 = some (lookup s) :=
    (pushed_input_public p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.lookupReg
  have reg12 : u.regs.get? .x12 = some (node s) :=
    (pushed_input_public p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.nodeReg
  obtain ⟨a, ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x26 .x10 (scratch s)
    (by simpa [prepared, Gpr.read, read_put_other] using reg10) rfl rfl
  obtain ⟨b, cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x9 .x11 (lookup s)
    (by simpa [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using reg11) rfl rfl
  obtain ⟨d, cd⟩ := cb.moveAt (j := (17 : SiteIndex)) entry .x18 .x12 (node s)
    (by simpa [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using reg12) rfl rfl
  have byte (k : Nat) (fit : k < 8) : (contextLoan s).Contains (context s + BitVec.ofNat 64 k) := by
    have valid : (contextLoan s).Valid := by
      change (scratch s + 8#64).toNat + 8 ≤ 2^64
      have bound := entry.contextValid
      rw [BitVec.toNat_add, show (8#64).toNat = 8 by rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    exact offset_in_region valid fit
  obtain ⟨e, ce⟩ := cd.loadAt (j := (18 : SiteIndex)) entry .x26 .x5 (scratch s) 8
    (by simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put])
    (fun k fit => .inl (byte k fit)) entry.contextAligned rfl rfl
  let at15 := writeAdvance base 14 u .x26 (scratch s) (sitePC base 15)
  let at16 := writeAdvance base 15 at15 .x9 (lookup s) (sitePC base 16)
  let at17 := writeAdvance base 16 at16 .x18 (node s) (sitePC base 17)
  have contextValue : mappedBytes (view p at17) (context s) 8 = mappedBytes (view p s) (context s) 8 := by
    apply mappedBytes_congr_at
    intro k fit
    exact cd.frame.inputByte entry (.inl (byte k fit)) (fun w => (entry.stableSeparate _ w).1 (byte k fit))
  obtain ⟨f, cf⟩ := ce.addAt (j := (19 : SiteIndex)) entry .x10 .x5 (mappedBytes (view p s) (context s) 8) 72
    (by
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
      exact congrArg some (contextValue)) rfl rfl
  obtain ⟨g, cg⟩ := cf.moveAt (j := (20 : SiteIndex)) entry .x11 .x18 (node s)
    (by simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h, ch⟩ := cg.addAt (j := (21 : SiteIndex)) entry .x12 .zero 0 32 rfl rfl rfl
  have access17 : observation at17 base 17 =
      ⟨sitePC base 17, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 17) (siteAt 17).encoding,
        some (context s, 8), none⟩ := by
    change Access.mk _ _ (some ((at17.regs.get? .x26).getD 0 + (8#12).signExtend 64, 8)) none = _
    simp [at17, at16, at15, prepared, writeAdvance, Gpr.write, read_put_other, read_put, context]
  dsimp only [at15, at16, at17] at access17
  have total := ((((((start.append a).append b).append d).append e).append f).append g).append h
  have ev14 := setup_register_event_public u s base 14 (by decide)
  have ev15 (x : Machine) := setup_register_event_public x s base 15 (by decide)
  have ev16 (x : Machine) := setup_register_event_public x s base 16 (by decide)
  have ev18 (x : Machine) := setup_register_event_public x s base 18 (by decide)
  have ev19 (x : Machine) := setup_register_event_public x s base 19 (by decide)
  have ev20 (x : Machine) := setup_register_event_public x s base 20 (by decide)
  refine ⟨_, ?_, ch, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [setupTrace, List.append_assoc, List.cons_append, List.nil_append,
      ev14, ev15, ev16, access17, ev18, ev19, ev20] using total
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [localId, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]

  · exact Discv5.Bucket.RISCV64.push_mem p s base 13
  · intro i fit
    obtain ⟨value, saved⟩ := entry.saved i fit
    have previous := (Discv5.Bucket.RISCV64.saved_values_equal p s base 13 i).trans saved
    match i with
    | 2 | 3 | 11 =>
      simp [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
    | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 =>
      exact ⟨value, by simpa [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put] using previous⟩
    | _ + 13 => omega

/-- Same-public completed calls share the first 21 actual retired observations. -/
theorem completed_public_setup_prefix {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    ∃ common suffix suffix', common.length = 21 ∧ trace = common ++ suffix ∧ otherTrace = common ++ suffix' := by
  obtain ⟨endA, setupA, _⟩ := setup_trace_run first
  obtain ⟨endB, setupB, _⟩ := setup_trace_run second
  obtain ⟨suffix, shape, _⟩ := replay_trace_prefix first left.1 left.2 setupA
  obtain ⟨suffix', shape', _⟩ := replay_trace_prefix second right.1 right.2 setupB
  refine ⟨spillsTrace p s base 13 (by decide) ++ setupTrace s base, suffix, suffix', ?_, shape, ?_⟩
  · simp [setupTrace, spills_trace_length]
  · rw [spills_trace_public pub, setup_trace_public pub]
    exact shape'


private theorem linked_equal_result_public {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (a : u.regs.get? .x10 = some (localId p s)) (b : u.regs.get? .x11 = some (node s))
    (n : u.regs.get? .x12 = some 32) :
    Discv5.Requirements.ByteEqual.RISCV64.referenceResult (view p u) u =
      if identifier (view p s) (localId p s) = identifier (view p s) (node s) then 1 else 0 := by
  simp only [Discv5.Requirements.ByteEqual.RISCV64.referenceResult, Discv5.Requirements.ByteEqual.RISCV64.count,
    Discv5.Model.ByteEqual.RISCV64.left, Discv5.Model.ByteEqual.RISCV64.right,
    Discv5.Model.ByteEqual.RISCV64.remaining, a, b, n, Option.getD_some]
  change Discv5.Reference.byteEqual _ _ 32 = _
  rw [compare_id]
  have sameLeft : identifier (view p u) (localId p s) = identifier (view p s) (localId p s) := by
    apply identifier_bytes.mpr
    intro j fits
    have yes : (localLoan p s).Contains (localId p s + BitVec.ofNat 64 j) := offset_in_region (local_valid entry) fits
    exact frame.inputByte entry (.inr (.inl yes)) (fun writes => (entry.stableSeparate _ writes).2.1 yes)
  have sameRight : identifier (view p u) (node s) = identifier (view p s) (node s) := by
    apply identifier_bytes.mpr
    intro j fits
    have yes := node_id_contains (offset_in_region (node_id_valid entry) fits)
    exact frame.inputByte entry (.inr (.inr (.inl yes))) (fun writes => (entry.stableSeparate _ writes).2.2 yes)
  rw [sameLeft, sameRight]


/-- The first linked byte comparison is entered with the caller's public
addresses, fixed length, and continuation. -/
theorem first_compare_witness {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ (before after : Machine) (events : List Discv5.Model.ByteEqual.RISCV64.Observation),
      Discv5.Requirements.ByteEqual.RISCV64.Entry (view p before) before ∧
      Discv5.Requirements.ByteEqual.RISCV64.Completed before after events ∧
      before.regs.get? .PC = some (childPC base .equal) ∧
      before.regs.get? .x1 = some (resumePC base 48) ∧
      before.regs.get? .x10 = some (localId p s) ∧ before.regs.get? .x11 = some (node s) ∧
      before.regs.get? .x12 = some 32 ∧ after.regs.get? .PC = some (resumePC base 48) ∧
      Cursor p s base 22 after ∧ after.mem = (spillMemory p s 13).mem ∧
      after.regs.get? .x9 = some (lookup s) ∧ after.regs.get? .x18 = some (node s) ∧
      (∀ i < 13, ∃ value, savedGpr after i = some value) ∧ after.regs.get? .x10 = some (if identifier (view p s) (localId p s) =
        identifier (view p s) (node s) then 1 else 0) ∧
      Replay base (link s) s
        ((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++
          [observation s base 21] ++ events.map equalAccess) after := by
  obtain ⟨v, setup, cursor, retainedLookup, retainedNode, a, b, n, mem, savedRegs⟩ := setup_trace_run entry
  let u := enterChild base 48 .equal v
  have marker : (48, Callee.equal) ∈ calls := by decide +kernel
  obtain ⟨edge, f, pc, returnArg, edgeMem⟩ :=
    enter_child entry cursor.frame 21 .equal cursor.pc (-10272) rfl rfl rfl (child_halfword entry .equal)
  have untouched (r : Register) (npc : r ≠ .nextPC) (ra : r ≠ .x1) (notPC : r ≠ .PC) :
      u.regs.get? r = v.regs.get? r := by
    exact (read_put_other _ _ _ _ notPC).trans
      ((read_put_other _ _ _ _ ra).trans (read_put_other _ _ _ _ npc))
  have argMap : u.regs.get? .x10 = some (localId p s) ∧ u.regs.get? .x11 = some (node s) ∧
      u.regs.get? .x12 = some 32 := by
    exact ⟨(untouched .x10 (by decide) (by decide) (by decide)).trans a,
      (untouched .x11 (by decide) (by decide) (by decide)).trans b,
      (untouched .x12 (by decide) (by decide) (by decide)).trans n⟩
  have sp : u.regs.get? .x2 = some (callerStack s).base :=
    (untouched .x2 (by decide) (by decide) (by decide)).trans cursor.stack
  have aligned : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have high := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := equal_entry entry f pc argMap.1 argMap.2.1 argMap.2.2 returnArg
    ⟨_, sp, aligned⟩ (local_valid entry) (node_id_valid entry)
    (fun _ inside => inside.elim (fun yes => .inr (.inl yes)) (fun yes => .inr (.inr (.inl (node_id_contains yes)))))
  obtain ⟨t, trace, run, done⟩ := child_terminates (base := base) checked_callees .equal p child
  have linkKnown : link u = resumePC base 48 := by
    unfold link
    rw [show u.regs.get? .x1 = some (resumePC base 48) from returnArg]
    rfl
  change t.regs.get? .PC = some (link u) at done
  rw [linkKnown] at done
  have nonstop : childPC base .equal ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .equal, child_code_listed base .equal, ?_⟩
    change (childPC base .equal).toNat ≤ (childPC base .equal).toNat ∧
      (childPC base .equal).toNat < (childPC base .equal).toNat + 36
    omega
  cases run with
  | equal call =>
    obtain ⟨ret, same⟩ := compare_returns (base := base) checked_callees child (ChildRun.equal call)
    rw [linked_equal_result_public entry f argMap.1 argMap.2.1 argMap.2.2] at ret
    have cursorDone : Cursor p s base 22 t :=
      ⟨frame_equal f same, done, (same.registers .x2 rfl).trans sp⟩
    have step := Replay.child .equal 48 marker pc nonstop returnArg (ChildRun.equal call) done (.done t)
    have joined := (setup.append edge).append step
    have ev := setup_register_event_public v s base 21 (by decide)
    refine ⟨u, t, _, child, call, pc, returnArg, argMap.1, argMap.2.1, argMap.2.2, done, cursorDone,
      same.memory.trans (edgeMem.trans mem), ?_, ?_, ?_, ret, ?_⟩
    · exact (same.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans retainedLookup)
    · exact (same.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans retainedNode)
    · intro i fit
      obtain ⟨value, val⟩ := savedRegs i fit
      match i with
      | 0 => exact ⟨resumePC base 48, (same.registers .x1 rfl).trans returnArg⟩
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
        exact ⟨value, (same.registers _ rfl).trans ((untouched _ (by decide) (by decide) (by decide)).trans val)⟩
      | _ + 13 => omega
    · simpa only [List.append_nil, ev] using joined


private theorem branch_after_compare {p : Placement} {s before : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 22 before)
    (known : ∃ value, before.regs.get? .x10 = some value) :
    ∃ after, Replay base (link s) before [observation s base 22] after := by
  obtain ⟨value, known⟩ := known
  have ready : Gpr.x10.read (prepared base 22 before) = some value := by
    simpa [prepared, Gpr.read, read_put_other] using known
  by_cases zero : value = 0#64
  · subst value
    obtain ⟨run, _⟩ := cursor.branchAt (j := (23 : SiteIndex)) entry .x10 0 false false 150 ready rfl rfl rfl
    exact ⟨_, by simpa using run⟩
  · obtain ⟨run, _⟩ := cursor.branchAt (j := (72 : SiteIndex)) entry .x10 value false true 150 ready rfl (by simp [zero]) rfl
    exact ⟨_, by simpa using run⟩

/-- Same-public calls agree through the entire first nested comparison. -/
theorem completed_public_first_compare_prefix {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    ∃ common suffix suffix', common.length = 315 ∧ trace = common ++ suffix ∧ otherTrace = common ++ suffix' := by
  obtain ⟨u, uFinal, a, entryA, callA, pcA, linkA, leftA, rightA, countA, retA, cursorA, memoryA, lookupA, nodeA, savedA, resultA, runA⟩ := first_compare_witness first
  obtain ⟨v, vFinal, b, entryB, callB, pcB, linkB, leftB, rightB, countB, retB, cursorB, memoryB, lookupB, nodeB, savedB, resultB, runB⟩ := first_compare_witness second
  have same : Discv5.Requirements.ByteEqual.RISCV64.PublicEq u v := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.PublicEq,
      Discv5.Model.ByteEqual.RISCV64.pc, Discv5.Model.ByteEqual.RISCV64.left,
      Discv5.Model.ByteEqual.RISCV64.right, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.remaining, Discv5.Model.ByteEqual.RISCV64.link, pcA, pcB, linkA, linkB,
      leftA, leftB, rightA, rightB, countA, countB, pub.localAddress, pub.nodeAddress]
  have events := checked_callees.compare.publicTrace (view p u) (view q v) u v uFinal vFinal a b
    entryA entryB same callA callB
  obtain ⟨expectedFinal, expected, expectedRun, expectedLength⟩ :=
    (checked_callees.compare.termination (view p u) u entryA).1
  obtain ⟨traceEq, _⟩ := equal_trace_unique entryA.returnOutside callA.1 expectedRun.1 callA.2 expectedRun.2
  have lengthA : a.length = 292 := by
    rw [traceEq, expectedLength]
    simp [Discv5.Requirements.ByteEqual.RISCV64.retirementBudget,
      Discv5.Requirements.ByteEqual.RISCV64.count, Discv5.Model.ByteEqual.RISCV64.remaining, countA]
  obtain ⟨_, branchA⟩ := branch_after_compare first cursorA ⟨_, resultA⟩
  obtain ⟨_, branchB⟩ := branch_after_compare second cursorB ⟨_, resultB⟩
  obtain ⟨suffix, shape, _⟩ := replay_trace_prefix first left.1 left.2 (runA.append branchA)
  obtain ⟨suffix', shape', _⟩ := replay_trace_prefix second right.1 right.2 (runB.append branchB)
  let common := ((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++
    [observation s base 21] ++ a.map equalAccess) ++ [observation s base 22]
  refine ⟨common, suffix, suffix', ?_, shape, ?_⟩
  · simp [common, setupTrace, spills_trace_length, lengthA]
  · dsimp only [common]
    rw [spills_trace_public pub, setup_trace_public pub,
      setup_register_event_public s t base 21 (by decide),
      setup_register_event_public s t base 22 (by decide), events]
    exact shape'




/-- Canonical restore observations for the caller's saved-register frame. -/
def restoresTrace (initial start : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => []
  | n + 1, fits => restoresTrace initial start base n (by omega) ++
      [observation (restored initial start base n) base ⟨73 + n, by omega⟩]

theorem restores_trace_run {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start)
    (pc : start.regs.get? .PC = some (restorePC base 0))
    (stack : start.regs.get? .x2 = some (callerStack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fits : n ≤ 13) :
    Replay base (link s) start (restoresTrace s start base n fits) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    simpa [restoresTrace] using (ih (by omega)).append (restore_one entry frame pc stack spilled n (by omega))

theorem restores_event_public {p q : Placement} {s t start other : Machine} {base : Address}
    (pub : SamePublic p q s t)
    (leftStack : start.regs.get? .x2 = some (callerStack s).base)
    (rightStack : other.regs.get? .x2 = some (callerStack t).base)
    (n : Nat) (fits : n < 13) :
    observation (restored s start base n) base ⟨73 + n, by omega⟩ =
      observation (restored t other base n) base ⟨73 + n, by omega⟩ := by
  have op := (restore_opcode n fits ⟨73+n, by omega⟩ rfl).2.2
  have left := (restored_keep s start base n .x2 (.inl rfl)).trans leftStack
  have right := (restored_keep t other base n .x2 (.inl rfl)).trans rightStack
  unfold observation observe
  rw [op]
  simp [baseRegister, left, right, callerStack, pub.stack]

theorem restores_trace_public {p q : Placement} {s t start other : Machine} {base : Address}
    (pub : SamePublic p q s t)
    (leftStack : start.regs.get? .x2 = some (callerStack s).base)
    (rightStack : other.regs.get? .x2 = some (callerStack t).base)
    (n : Nat) (fits : n ≤ 13) :
    restoresTrace s start base n fits = restoresTrace t other base n fits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [restoresTrace]
    rw [ih (by omega), restores_event_public pub leftStack rightStack n (by omega)]

open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.Bucket.RISCV64 (saved_put add_immediate advance advanceData put_replace savedGpr)

private theorem deallocate_public_trace {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some (base + 230#64)) (sp : s.regs.get? .x2 = some (callerStack initial).base) :
    Replay base (link initial) s [observation s base 86]
      (advanceData s (base + 232#64) .x2 (stackPointer initial)) := by
  let next := put s .nextPC (base + 232#64)
  have read : (rX_bits (.Regidx 2)).run next = .ok (callerStack initial).base next := by
    have sr : next.regs.get? .x2 = some (callerStack initial).base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 _ sr]
  have total : (callerStack initial).base + 112#64 = stackPointer initial := by
    change stackPointer initial - 112#64 + 112#64 = stackPointer initial
    exact BitVec.sub_add_cancel _ _
  have updated : (wX_bits (.Regidx 2) ((callerStack initial).base + (112 : BitVec 12).signExtend 64)).run next =
      .ok () (put next .x2 (stackPointer initial)) := by
    erw [show (112 : BitVec 12).signExtend 64 = 112#64 from rfl, total]
    rfl
  have effect : (executeScalar (siteAt 86).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 86).offset + BitVec.ofNat 64 (siteAt 86).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stackPointer initial)) := by
    change (executeScalar (.ITYPE (112, .Regidx 2, .Regidx 2, .ADDI))).run (put s .nextPC (base + 230#64 + 2#64)) = _
    have fall : base + 230#64 + 2#64 = base + 232#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    exact add_immediate 112 (.Regidx 2) (.Regidx 2) (callerStack initial).base read updated
  exact retire_at entry frame 86 atPC effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

private theorem return_link_public_trace {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some (base + 232#64)) (ra : s.regs.get? .x1 = some (link initial)) :
    Replay base (link initial) s [observation s base 87] (advance s (link initial)) := by
  let next := put s .nextPC (base + 234#64)
  have nextFrame := frame.put .nextPC (base + 234#64) rfl
  obtain ⟨compressed, noLandingPad, _⟩ := entry.platform.profile next nextFrame.stable.1
  have aligned := halfword_aligned_of_toNat _ entry.linkAligned
  have native := run_link_return next (link initial) (base + 234#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned compressed noLandingPad
  have effect : (executeScalar (siteAt 87).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 87).offset + BitVec.ofNat 64 (siteAt 87).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (link initial)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run (put s .nextPC (base + 232#64 + 2#64)) = _
    have fall : base + 232#64 + 2#64 = base + 234#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    simpa only [next, put_replace] using native
  exact retire_at entry frame 87 atPC effect (read_put _ _ _)


private theorem restore_complete_witness {p : Placement} {initial start : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial start)
    (pc : start.regs.get? .PC = some (restorePC base 0))
    (sp : start.regs.get? .x2 = some (callerStack initial).base) (mem : SpillIntact p initial start) :
    ∃ final, Replay base (link initial) start
      (restoresTrace initial start base 13 (by decide) ++ [observation initial base 86, observation initial base 87]) final ∧
      final.regs.get? .PC = some (link initial) := by
  let spill := restored initial start base 13
  let popped := advanceData spill (base + 232#64) .x2 (stackPointer initial)
  let final := advance popped (link initial)
  have native := restores_trace_run entry frame pc sp mem 13 (by decide)
  have frameRestored : Frame p initial spill := restored_frame frame 13
  have stackRestored : spill.regs.get? .x2 = some (callerStack initial).base :=
    (restored_keep initial start base 13 .x2 (.inl rfl)).trans sp
  have release := deallocate_public_trace entry frameRestored (restored_pc pc 13) stackRestored
  have framePopped : Frame p initial popped := advance_data_frame frameRestored _ .x2 _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr initial i := by
    unfold popped advanceData
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_saved entry 13 i (by decide) fit
  have ra : popped.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans entry.linkReg
  have last := return_link_public_trace entry framePopped (read_put _ _ _) ra
  refine ⟨final, ?_, read_put _ _ _⟩
  have ev86 : observation spill base 86 = observation initial base 86 := rfl
  have ev87 : observation popped base 87 = observation initial base 87 := rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append, ev86, ev87] using (native.append release).append last


private theorem self_finish_witness {p : Placement} {s before : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 22 before)
    (memory : before.mem = (spillMemory p s 13).mem) (result : before.regs.get? .x10 = some 1) :
    ∃ start final, start.regs.get? .x2 = some (callerStack s).base ∧
      Replay base (link s) before
        ([observation s base 22, observation s base 72] ++ restoresTrace s start base 13 (by decide) ++
          [observation s base 86, observation s base 87]) final ∧
      final.regs.get? .PC = some (link s) := by
  have ready : Gpr.x10.read (prepared base 22 before) = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans result
  obtain ⟨branch, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 1 false true 150 ready rfl rfl rfl
  have intact : SpillIntact p s (jumpTo before (sitePC base 72)) := by
    intro a _
    exact congrArg (fun m => m[(p.physical a).toNat]?) memory
  let start := writeAdvance base 72 (jumpTo before (sitePC base 72)) .x10
    (0#64 + (0#12).signExtend 64) (sitePC base 73)
  obtain ⟨zero, zeroDone⟩ := branchDone.addAt (j := (73 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  have startIntact : SpillIntact p s start := intact.same (rfl : start.mem = (jumpTo before (sitePC base 72)).mem)
  obtain ⟨final, rest, pc⟩ := restore_complete_witness entry zeroDone.frame zeroDone.pc zeroDone.stack startIntact
  have trace := (branch.append zero).append rest
  have ev22 : observation before base 22 = observation s base 22 := rfl
  have ev72 : observation (jumpTo before (sitePC base 72)) base 72 = observation s base 72 := rfl
  refine ⟨start, final, zeroDone.stack, ?_, pc⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append, ev22, ev72] using trace


/-- The complete rejection trace is public when the incoming ID is local. -/
theorem completed_public_trace_local {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (self : identifier (view p s) (localId p s) = identifier (view p s) (node s))
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    trace = otherTrace := by
  have selfB : identifier (view q t) (localId q t) = identifier (view q t) (node t) := by
    rw [← pub.localId, ← pub.incomingId]
    exact self
  obtain ⟨u, uFinal, a, entryA, callA, pcA, linkA, leftA, rightA, countA, retA, cursorA, memoryA, lookupA, nodeA, savedA, resultA, runA⟩ := first_compare_witness first
  obtain ⟨v, vFinal, b, entryB, callB, pcB, linkB, leftB, rightB, countB, retB, cursorB, memoryB, lookupB, nodeB, savedB, resultB, runB⟩ := first_compare_witness second
  have same : Discv5.Requirements.ByteEqual.RISCV64.PublicEq u v := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.PublicEq,
      Discv5.Model.ByteEqual.RISCV64.pc, Discv5.Model.ByteEqual.RISCV64.left,
      Discv5.Model.ByteEqual.RISCV64.right, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.remaining, Discv5.Model.ByteEqual.RISCV64.link,
      pcA, pcB, linkA, linkB, leftA, leftB, rightA, rightB, countA, countB, pub.localAddress, pub.nodeAddress]
  have events := checked_callees.compare.publicTrace (view p u) (view q v) u v uFinal vFinal a b
    entryA entryB same callA callB
  rw [if_pos self] at resultA
  rw [if_pos selfB] at resultB
  obtain ⟨startA, endA, stackA, tailA, doneA⟩ := self_finish_witness first cursorA memoryA resultA
  obtain ⟨startB, endB, stackB, tailB, doneB⟩ := self_finish_witness second cursorB memoryB resultB
  obtain ⟨shapeA, _⟩ := replay_trace_unique first left.1 left.2 (runA.append tailA) doneA
  obtain ⟨shapeB, _⟩ := replay_trace_unique second right.1 right.2 (runB.append tailB) doneB
  rw [shapeA, shapeB, spills_trace_public pub, setup_trace_public pub,
    setup_register_event_public s t base 21 (by decide),
    setup_register_event_public s t base 22 (by decide), events,
    restores_trace_public pub stackA stackB]
  rfl


/-- On the nonlocal path, construct the linked candidate-search execution. -/
theorem first_find_witness {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s)) :
    ∃ (eqBefore eqAfter before after : Machine) (eqEvents : List Discv5.Model.ByteEqual.RISCV64.Observation)
      (events : List Discv5.CandidateFind.RISCV64.Event),
      Discv5.Requirements.ByteEqual.RISCV64.Entry (view p eqBefore) eqBefore ∧
      Discv5.Requirements.ByteEqual.RISCV64.Completed eqBefore eqAfter eqEvents ∧
      eqBefore.regs.get? .PC = some (childPC base .equal) ∧
      eqBefore.regs.get? .x1 = some (resumePC base 48) ∧
      eqBefore.regs.get? .x10 = some (localId p s) ∧ eqBefore.regs.get? .x11 = some (node s) ∧
      eqBefore.regs.get? .x12 = some 32 ∧
      Discv5.CandidateFind.RISCV64.Entry p before (childPC base .find) ∧
      Discv5.CandidateFind.RISCV64.Completed (childPC base .find) before after events ∧
      Frame p s before ∧ before.mem = (spillMemory p s 13).mem ∧
      before.regs.get? .x10 = some (lookup s) ∧ before.regs.get? .x11 = some (node s) ∧
      before.regs.get? .x2 = some (callerStack s).base ∧ before.regs.get? .x1 = some (resumePC base 58) ∧
      Cursor p s base 26 after ∧ SpillIntact p s after ∧
      after.regs.get? .x9 = some (lookup s) ∧ after.regs.get? .x18 = some (node s) ∧ KnownTable p s after ∧
      Discv5.CandidateFind.RISCV64.Returned p before after ∧
      Replay base (link s) s
        (((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++
          [observation s base 21] ++ eqEvents.map equalAccess) ++
          [observation s base 22, observation s base 23, observation s base 24, observation s base 25] ++ events.map findAccess) after := by
  obtain ⟨eqBefore, eqAfter, eqEvents, eqEntry, eqCall, eqPC, eqLink, eqA, eqB, eqN,
    eqRet, cursor, mem, keepLookup, keepNode, savedRegs, ret, run⟩ := first_compare_witness entry
  rw [if_neg distinct] at ret
  have known : Gpr.x10.read (prepared base 22 eqAfter) = some 0 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  let a := jumpTo eqAfter (sitePC base 23)
  obtain ⟨branchRun, ca⟩ := cursor.branchAt (j := (23 : SiteIndex)) entry .x10 0 false false 150 known rfl rfl rfl
  let b := writeAdvance base 23 a .x10 (lookup s) (sitePC base 24)
  obtain ⟨first, cb⟩ := ca.moveAt (j := (24 : SiteIndex)) entry .x10 .x9 (lookup s)
    (by simpa [prepared, jumpTo, Gpr.read, read_put_other] using keepLookup) rfl rfl
  let c := writeAdvance base 24 b .x11 (node s) (sitePC base 25)
  obtain ⟨second, cc⟩ := cb.moveAt (j := (25 : SiteIndex)) entry .x11 .x18 (node s)
    (by simpa [prepared, jumpTo, writeAdvance, Gpr.read, Gpr.write, read_put_other] using keepNode) rfl rfl
  let before := enterChild base 58 .find c
  obtain ⟨jump, frame, pc, returnReg, _⟩ :=
    enter_child entry cc.frame 25 .find cc.pc (-234) rfl rfl rfl (child_halfword entry .find)
  have memBefore : before.mem = (spillMemory p s 13).mem := mem
  have callA0 : before.regs.get? .x10 = some (lookup s) := by
    simp [before, c, b, writeAdvance, prepared, enterChild, Gpr.write, read_put, read_put_other]
  have callA1 : before.regs.get? .x11 = some (node s) := by
    simp [before, c, writeAdvance, prepared, enterChild, Gpr.write, read_put, read_put_other]
  have sp : before.regs.get? .x2 = some (callerStack s).base := by
    simpa [before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write, read_put_other] using cursor.stack
  have savedBefore (i : Nat) (fit : i < 13) : ∃ v, savedGpr before i = some v := by
    obtain ⟨v, val⟩ := savedRegs i fit
    match i with
    | 0 => exact ⟨resumePC base 58, returnReg⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact ⟨v, by simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using val⟩
    | _ + 13 => omega
  have child := find_entry entry frame pc callA0 callA1 sp returnReg
    (lookup_count_before_find entry memBefore callA0) savedBefore
  obtain ⟨out, trace, executed, _⟩ := child_terminates (base := base) checked_callees .find p child
  obtain ⟨result, abi, outside, metadata⟩ := find_returns checked_callees child executed
  have bound : link before = resumePC base 58 := by
    unfold link
    rw [show before.regs.get? .x1 = some (resumePC base 58) from returnReg]
    rfl
  have resume : out.regs.get? .PC = some (resumePC base 58) := abi.1.trans (congrArg some bound)
  have nonstop : childPC base .find ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .find, child_code_listed base .find, ?_⟩
    change (childPC base .find).toNat ≤ (childPC base .find).toNat ∧
      (childPC base .find).toNat < (childPC base .find).toNat + 112
    omega
  have childStackFits := childStack_base sp
  have restore : SpillIntact p s out := by
    intro addr own
    have low : (childStack s).base.toNat = (stackPointer s).toNat - 224 := by
      exact BitVec.toNat_sub_of_le (by have h := entry.stackBelow; exact h)
    have here := stack_nat entry
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := by
        intro hit
        have other : (childStack s).Contains addr := hit ▸ writeChild
        change (childStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (childStack s).base.toNat + 112 at other
        change (callerStack s).base.toNat ≤ addr.toNat ∧ addr.toNat < (callerStack s).base.toNat + 112 at own
        rw [low] at other
        rw [here] at own
        have noted := entry.stackBelow
        omega
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild)) (.inr (.inl own)) alias.symm
    exact (outside _ apart).trans (congrArg (fun memory => memory[(p.physical addr).toNat]?) memBefore)
  have keptLookup : out.regs.get? .x9 = some (lookup s) :=
    (abi.2.2.1 2 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepLookup)
  have keptNode : out.regs.get? .x18 = some (node s) :=
    (abi.2.2.1 3 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepNode)
  have table : KnownTable p s out := by
    intro addr inside
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := fun hit => entry.stackSeparate addr (.inr (hit ▸ writeChild)) inside
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild))
        (.inl (.inr (.inr (.inr (.inl inside))))) alias.symm
    change (out.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [outside _ apart]
    exact lookup_byte_before_find entry memBefore inside
  cases executed with
  | find call =>
    have step := Replay.child .find 58 (by decide +kernel) pc nonstop returnReg (ChildRun.find call) resume (.done out)
    have joined := ((((run.append branchRun).append first).append second).append jump).append step
    have ev22 := setup_register_event_public eqAfter s base 22 (by decide)
    have ev23 (x : Machine) := setup_register_event_public x s base 23 (by decide)
    have ev24 (x : Machine) := setup_register_event_public x s base 24 (by decide)
    have ev25 (x : Machine) := setup_register_event_public x s base 25 (by decide)
    refine ⟨eqBefore, eqAfter, before, out, eqEvents, _, eqEntry, eqCall, eqPC, eqLink, eqA, eqB, eqN,
      child, call, frame, memBefore, callA0, callA1, sp, returnReg,
      ⟨frame.find entry abi.2.2.2 childStackFits outside metadata, resume, abi.2.1.trans sp⟩, restore, keptLookup, keptNode, table, result, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, ev22, ev23, ev24, ev25] using joined


/-- Public lookup identifiers remain public at the search callee boundary. -/
theorem find_public_inputs {p q : Placement} {s t beforeA beforeB : Machine} {base : Address}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (frameA : Frame p s beforeA) (frameB : Frame q t beforeB)
    (memoryA : beforeA.mem = (spillMemory p s 13).mem) (memoryB : beforeB.mem = (spillMemory q t 13).mem)
    (argA : beforeA.regs.get? .x10 = some (lookup s)) (argB : beforeB.regs.get? .x10 = some (lookup t))
    (nodeA : beforeA.regs.get? .x11 = some (node s)) (nodeB : beforeB.regs.get? .x11 = some (node t))
    (spA : beforeA.regs.get? .x2 = some (callerStack s).base) (spB : beforeB.regs.get? .x2 = some (callerStack t).base)
    (linkA : beforeA.regs.get? .x1 = some (resumePC base 58)) (linkB : beforeB.regs.get? .x1 = some (resumePC base 58)) :
    Discv5.CandidateFind.RISCV64.PublicEq p q beforeA beforeB := by
  have nodeByteA (j : Nat) (fit : j < 32) :
      (view p beforeA).byteAt (node s + BitVec.ofNat 64 j) = (view p s).byteAt (node s + BitVec.ofNat 64 j) := by
    have inside := node_id_contains (offset_in_region (node_id_valid first) fit)
    exact frameA.inputByte first (.inr (.inr (.inl inside))) (fun own => (first.stableSeparate _ own).2.2 inside)
  have nodeByteB (j : Nat) (fit : j < 32) :
      (view q beforeB).byteAt (node t + BitVec.ofNat 64 j) = (view q t).byteAt (node t + BitVec.ofNat 64 j) := by
    have inside := node_id_contains (offset_in_region (node_id_valid second) fit)
    exact frameB.inputByte second (.inr (.inr (.inl inside))) (fun own => (second.stableSeparate _ own).2.2 inside)
  have countA := lookup_count_before_find first memoryA argA
  have countB := lookup_count_before_find second memoryB argB
  unfold Discv5.CandidateFind.RISCV64.PublicEq
  refine ⟨?_, ?_, ?_, countA.trans (pub.countEq.trans countB.symm), ?_, ?_, ?_⟩
  · simp [Discv5.CandidateFind.RISCV64.stackPointer, spA, spB, callerStack, pub.stack]
  · simp [Discv5.CandidateFind.RISCV64.lookup, argA, argB, pub.lookupAddress]
  · simp [Discv5.CandidateFind.RISCV64.needle, nodeA, nodeB, pub.nodeAddress]
  · simp [link, linkA, linkB]
  · intro j fit
    simp only [Discv5.CandidateFind.RISCV64.request, Discv5.CandidateFind.RISCV64.needle, nodeA, nodeB, Option.getD_some]
    rw [nodeByteA j fit, nodeByteB j fit]
    exact (identifier_bytes.mp pub.incomingId) j fit
  · intro i iFit j fit
    have inA : i < capacity := by rw [countA] at iFit; have := first.countLimit; omega
    have inB : i < capacity := inA
    have slotA := slot_id_inside first inA (offset_in_region (slot_id_valid first inA) fit)
    have slotB := slot_id_inside second inB (offset_in_region (slot_id_valid second inB) fit)
    simp only [Discv5.CandidateFind.RISCV64.slotData, Discv5.CandidateFind.RISCV64.lookup, argA, argB, Option.getD_some]
    change (view p beforeA).byteAt (slot s i + BitVec.ofNat 64 j) =
      (view q beforeB).byteAt (slot t i + BitVec.ofNat 64 j)
    rw [lookup_byte_before_find first memoryA slotA, lookup_byte_before_find second memoryB slotB]
    apply identifier_bytes.mp (pub.candidates i ?_) j fit
    rw [countA] at iFit
    exact iFit


/-- Nonlocal executions agree through the linked candidate-search call. -/
theorem completed_public_find_prefix {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    ∃ common suffix suffix', 318 ≤ common.length ∧ trace = common ++ suffix ∧ otherTrace = common ++ suffix' := by
  have distinctB : identifier (view q t) (localId q t) ≠ identifier (view q t) (node t) := by
    rw [← pub.localId, ← pub.incomingId]
    exact distinct
  obtain ⟨eqA, eqFinalA, beforeA, outA, a, x, eqEntryA, eqCallA, eqPcA, eqLinkA, eqLeftA, eqRightA, eqCountA,
    entryA, callA, frameA, memA, argA, nodeA, spA, linkA, cursorA, spilledA, _, _, _, resultA, runA⟩ := first_find_witness first distinct
  obtain ⟨eqB, eqFinalB, beforeB, outB, b, y, eqEntryB, eqCallB, eqPcB, eqLinkB, eqLeftB, eqRightB, eqCountB,
    entryB, callB, frameB, memB, argB, nodeB, spB, linkB, cursorB, spilledB, _, _, _, resultB, runB⟩ := first_find_witness second distinctB
  have equalPublic : Discv5.Requirements.ByteEqual.RISCV64.PublicEq eqA eqB := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.PublicEq,
      Discv5.Model.ByteEqual.RISCV64.pc, Discv5.Model.ByteEqual.RISCV64.left,
      Discv5.Model.ByteEqual.RISCV64.right, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.remaining, Discv5.Model.ByteEqual.RISCV64.link,
      eqPcA, eqPcB, eqLinkA, eqLinkB, eqLeftA, eqLeftB, eqRightA, eqRightB,
      eqCountA, eqCountB, pub.localAddress, pub.nodeAddress]
  have equalEvents := checked_callees.compare.publicTrace (view p eqA) (view q eqB) eqA eqB eqFinalA eqFinalB a b
    eqEntryA eqEntryB equalPublic eqCallA eqCallB
  have findPublic := find_public_inputs first second pub frameA frameB memA memB argA argB nodeA nodeB spA spB linkA linkB
  have findEvents := checked_callees.find.publicTrace p q beforeA beforeB (childPC base .find) outA outB x y
    entryA entryB findPublic callA callB
  obtain ⟨expectedFinal, expected, expectedRun, expectedLength⟩ :=
    (checked_callees.compare.termination (view p eqA) eqA eqEntryA).1
  obtain ⟨traceEq, _⟩ := equal_trace_unique eqEntryA.returnOutside eqCallA.1 expectedRun.1 eqCallA.2 expectedRun.2
  have lengthA : a.length = 292 := by
    rw [traceEq, expectedLength]
    simp [Discv5.Requirements.ByteEqual.RISCV64.retirementBudget,
      Discv5.Requirements.ByteEqual.RISCV64.count, Discv5.Model.ByteEqual.RISCV64.remaining, eqCountA]
  obtain ⟨suffix, shape, _⟩ := replay_trace_prefix first left.1 left.2 runA
  obtain ⟨suffix', shape', _⟩ := replay_trace_prefix second right.1 right.2 runB
  let common := ((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++
    [observation s base 21] ++ a.map equalAccess) ++
    [observation s base 22, observation s base 23, observation s base 24, observation s base 25] ++ x.map findAccess
  refine ⟨common, suffix, suffix', ?_, shape, ?_⟩
  · simp [common, setupTrace, spills_trace_length, lengthA]
    omega
  · dsimp only [common]
    rw [spills_trace_public pub, setup_trace_public pub,
      setup_register_event_public s t base 21 (by decide),
      setup_register_event_public s t base 22 (by decide),
      setup_register_event_public s t base 23 (by decide),
      setup_register_event_public s t base 24 (by decide),
      setup_register_event_public s t base 25 (by decide), equalEvents, findEvents]
    exact shape'


private theorem duplicate_finish_witness {p : Placement} {s before current : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 26 current) (spilled : SpillIntact p s current)
    (memory : before.mem = (spillMemory p s 13).mem)
    (lookupReg : before.regs.get? .x10 = some (lookup s)) (nodeReg : before.regs.get? .x11 = some (node s))
    (returned : Discv5.CandidateFind.RISCV64.Returned p before current)
    (duplicate : alreadyKnown (readNode (view p s) (node s)) (active p s s) = true) :
    ∃ start final, start.regs.get? .x2 = some (callerStack s).base ∧
      Replay base (link s) current
        ([observation s base 26, observation s base 72] ++ restoresTrace s start base 13 (by decide) ++
          [observation s base 86, observation s base 87]) final ∧
      final.regs.get? .PC = some (link s) := by
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg returned
  have branchTest : ((v == 0#64) == false) = true := by
    rw [duplicate] at test
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 current) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  obtain ⟨branch, branchDone⟩ := cursor.branchAt (j := (72 : SiteIndex)) entry .x10 v false true 140 known rfl branchTest rfl
  let start := writeAdvance base 72 (jumpTo current (sitePC base 72)) .x10
    (0#64 + (0#12).signExtend 64) (sitePC base 73)
  obtain ⟨zero, zeroDone⟩ := branchDone.addAt (j := (73 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  have intact : SpillIntact p s start := spilled.same (rfl : start.mem = current.mem)
  obtain ⟨final, rest, pc⟩ := restore_complete_witness entry zeroDone.frame zeroDone.pc zeroDone.stack intact
  have trace := (branch.append zero).append rest
  have ev26 : observation current base 26 = observation s base 26 := rfl
  have ev72 : observation (jumpTo current (sitePC base 72)) base 72 = observation s base 72 := rfl
  refine ⟨start, final, zeroDone.stack, ?_, pc⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append, ev26, ev72] using trace

/-- A known candidate takes a public, deterministic rejection trace. -/
theorem completed_public_trace_duplicate {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (duplicate : alreadyKnown (readNode (view p s) (node s)) (active p s s) = true)
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    trace = otherTrace := by
  have distinctB : identifier (view q t) (localId q t) ≠ identifier (view q t) (node t) := by
    rw [← pub.localId, ← pub.incomingId]
    exact distinct
  have duplicateB : alreadyKnown (readNode (view q t) (node t)) (active q t t) = true := by
    have sameKnown : alreadyKnown (readNode (view p s) (node s)) (active p s s) =
        alreadyKnown (readNode (view q t) (node t)) (active q t t) := by
      rw [known_by_ids, known_by_ids, candidate_ids_public pub]
      simp only [readNode]
      rw [pub.incomingId]
    exact sameKnown.symm.trans duplicate
  obtain ⟨eqA, eqFinalA, beforeA, outA, a, x, eqEntryA, eqCallA, eqPcA, eqLinkA, eqLeftA, eqRightA, eqCountA,
    entryA, callA, frameA, memA, argA, nodeA, spA, linkA, cursorA, spilledA, _, _, _, resultA, runA⟩ := first_find_witness first distinct
  obtain ⟨eqB, eqFinalB, beforeB, outB, b, y, eqEntryB, eqCallB, eqPcB, eqLinkB, eqLeftB, eqRightB, eqCountB,
    entryB, callB, frameB, memB, argB, nodeB, spB, linkB, cursorB, spilledB, _, _, _, resultB, runB⟩ := first_find_witness second distinctB
  have equalPublic : Discv5.Requirements.ByteEqual.RISCV64.PublicEq eqA eqB := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.PublicEq,
      Discv5.Model.ByteEqual.RISCV64.pc, Discv5.Model.ByteEqual.RISCV64.left,
      Discv5.Model.ByteEqual.RISCV64.right, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.remaining, Discv5.Model.ByteEqual.RISCV64.link,
      eqPcA, eqPcB, eqLinkA, eqLinkB, eqLeftA, eqLeftB, eqRightA, eqRightB,
      eqCountA, eqCountB, pub.localAddress, pub.nodeAddress]
  have equalEvents := checked_callees.compare.publicTrace (view p eqA) (view q eqB) eqA eqB eqFinalA eqFinalB a b
    eqEntryA eqEntryB equalPublic eqCallA eqCallB
  have findPublic := find_public_inputs first second pub frameA frameB memA memB argA argB nodeA nodeB spA spB linkA linkB
  have findEvents := checked_callees.find.publicTrace p q beforeA beforeB (childPC base .find) outA outB x y
    entryA entryB findPublic callA callB
  obtain ⟨startA, endA, stackA, tailA, doneA⟩ :=
    duplicate_finish_witness first cursorA spilledA memA argA nodeA resultA duplicate
  obtain ⟨startB, endB, stackB, tailB, doneB⟩ :=
    duplicate_finish_witness second cursorB spilledB memB argB nodeB resultB duplicateB
  obtain ⟨shapeA, _⟩ := replay_trace_unique first left.1 left.2 (runA.append tailA) doneA
  obtain ⟨shapeB, _⟩ := replay_trace_unique second right.1 right.2 (runB.append tailB) doneB
  rw [shapeA, shapeB, spills_trace_public pub, setup_trace_public pub,
    setup_register_event_public s t base 21 (by decide),
    setup_register_event_public s t base 22 (by decide),
    setup_register_event_public s t base 23 (by decide),
    setup_register_event_public s t base 24 (by decide),
    setup_register_event_public s t base 25 (by decide), equalEvents, findEvents,
    restores_trace_public pub stackA stackB]
  rfl

theorem nearer_at_public {p q : Placement} {s t : Machine}
    (pub : SamePublic p q s t) {i : Nat} (inside : i < count p s s) :
    nearerAt p s i = nearerAt q t i := by
  change decide (distance (identifier (view p s) (node s)) (identifier (view p s) (lookup s)) <
      distance (identifier (view p s) (slot s i)) (identifier (view p s) (lookup s))) =
    decide (distance (identifier (view q t) (node t)) (identifier (view q t) (lookup t)) <
      distance (identifier (view q t) (slot t i)) (identifier (view q t) (lookup t)))
  rw [pub.incomingId, pub.targetId, pub.candidates i inside]

theorem remaining_position_public {p q : Placement} {s t : Machine}
    (pub : SamePublic p q s t) (i n : Nat) (fits : i + n ≤ count p s s) :
    remainingPosition p s i n = remainingPosition q t i n := by
  induction n generalizing i with
  | zero => simp [remainingPosition]
  | succ n ih =>
    have current := nearer_at_public pub (i := i) (by omega)
    cases comparison : nearerAt q t i with
    | true => simp [remainingPosition, List.range'_succ, current, comparison]
    | false =>
      have tail := ih (i+1) (by omega)
      unfold remainingPosition at tail ⊢
      simp [List.range'_succ, current, comparison]
      omega

def scanSetupTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 29, observation s base 30, observation s base 31,
   observation s base 32, observation s base 33, observation s base 34,
   observation s base 35]

theorem closer_setup_public_run {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (more : i < count p s s) :
    ∃ u, Replay base (link s) t (scanSetupTrace s base) u ∧ ScanCursor p s base 36 i u ∧
      u.regs.get? .x10 = some (node s) ∧ u.regs.get? .x11 = some (slot s i) ∧
      u.regs.get? .x12 = some (lookup s) := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  let index := BitVec.ofNat 64 i
  let size := BitVec.ofNat 64 (count p s s)
  have branchTest : (if false then decide (index.toNat < size.toNat) else decide (size.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [bitvec_count entry, bitvec_index (Nat.le_of_lt fit)]
    simp only [decide_eq_false_iff_not]
    omega
  let at30 := jumpTo t (sitePC base 30)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (30 : SiteIndex)) entry .x19 .x20 index size false false 32
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (31 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  obtain ⟨c, cc⟩ := cb.multiplyAt (j := (32 : SiteIndex)) entry .x11 .x19 .x17 index 112
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨d, cd⟩ := cc.sumAt (j := (33 : SiteIndex)) entry .x11 .x11 .x9
    (BitVec.ofNat 64 (i * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, index, scale_product i fit])
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨e, ce⟩ := cd.addAt (j := (34 : SiteIndex)) entry .x11 .x11
    (BitVec.ofNat 64 (i * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨f, cf⟩ := ce.moveAt (j := (35 : SiteIndex)) entry .x10 .x18 (node s)
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg) rfl rfl
  obtain ⟨g, cg⟩ := cf.moveAt (j := (36 : SiteIndex)) entry .x12 .x9 (lookup s)
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  have run := (((((a.append b).append c).append d).append e).append f).append g
  refine ⟨_, ?_,
    ⟨cg, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [scanSetupTrace, observation, observe, siteAt, sites, List.append_assoc] using run
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]


private theorem public_linked_closer_result {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (table : KnownTable p s t) (frame : Frame p s t) (fit : i < capacity)
    (left : t.regs.get? .x10 = some (node s))
    (right : t.regs.get? .x11 = some (slot s i))
    (target : t.regs.get? .x12 = some (lookup s)) :
    Discv5.Requirements.Closer.RISCV64.referenceResult (view p t) t = closerBit p s i := by
  have leftId : identifier (view p t) (node s) = identifier (view p s) (node s) := by
    apply identifier_bytes.mpr
    intro j yes
    have inside := node_id_contains (offset_in_region (node_id_valid entry) yes)
    exact frame.inputByte entry (.inr (.inr (.inl inside))) (fun w => (entry.stableSeparate _ w).2.2 inside)
  have rightId : identifier (view p t) (slot s i) = identifier (view p s) (slot s i) := by
    apply identifier_bytes.mpr
    intro j yes
    exact table _ (slot_id_inside entry fit (offset_in_region (slot_id_valid entry fit) yes))
  have targetId : identifier (view p t) (lookup s) = identifier (view p s) (lookup s) := by
    apply identifier_bytes.mpr
    intro j yes
    exact table _ (lookup_id_inside (offset_in_region (lookup_id_valid entry) yes))
  simp only [Discv5.Requirements.Closer.RISCV64.referenceResult, Discv5.Model.Closer.RISCV64.left,
    Discv5.Model.Closer.RISCV64.right, Discv5.Model.Closer.RISCV64.target, left, right, target, Option.getD_some]
  change Discv5.Reference.Closer.compare (identifier (view p t) (node s))
    (identifier (view p t) (slot s i)) (identifier (view p t) (lookup s)) = _
  rw [leftId, rightId, targetId]
  rfl


theorem closer_public_witness {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (more : i < count p s s) :
    ∃ (before after : Machine) (events : List Discv5.Model.Closer.RISCV64.Observation),
      Discv5.Requirements.Closer.RISCV64.Entry (view p before) before ∧
      Discv5.Requirements.Closer.RISCV64.Completed before after events ∧
      Frame p s before ∧ KnownTable p s before ∧
      before.regs.get? .PC = some (childPC base .closer) ∧
      before.regs.get? .x1 = some (resumePC base 92) ∧
      before.regs.get? .x10 = some (node s) ∧ before.regs.get? .x11 = some (slot s i) ∧
      before.regs.get? .x12 = some (lookup s) ∧
      ScanCursor p s base 37 i after ∧ after.regs.get? .x10 = some (closerBit p s i) ∧
      Replay base (link s) t (scanSetupTrace s base ++ [observation s base 36] ++ events.map closerAccess) after := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  obtain ⟨atCall, setup, state, left, right, target⟩ := closer_setup_public_run entry start more
  let before := enterChild base 92 .closer atCall
  obtain ⟨edge, frame, pc, linkReg, mem⟩ := enter_child entry state.cursor.frame 36 .closer
    state.cursor.pc (-156) rfl rfl rfl (child_halfword entry .closer)
  have untouched (r : Register) (next : r ≠ .nextPC) (ra : r ≠ .x1) (pc : r ≠ .PC) :
      before.regs.get? r = atCall.regs.get? r :=
    (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ ra).trans (read_put_other _ _ _ _ next))
  have sp : before.regs.get? .x2 = some (callerStack s).base :=
    (untouched .x2 (by decide) (by decide) (by decide)).trans state.cursor.stack
  have aligned : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have h := entry.stackBelow
    have a := entry.stackAligned
    omega
  have a0 : before.regs.get? .x10 = some (node s) :=
    (untouched .x10 (by decide) (by decide) (by decide)).trans left
  have a1 : before.regs.get? .x11 = some (slot s i) :=
    (untouched .x11 (by decide) (by decide) (by decide)).trans right
  have a2 : before.regs.get? .x12 = some (lookup s) :=
    (untouched .x12 (by decide) (by decide) (by decide)).trans target
  have grant := closer_entry entry frame pc a0 a1 a2 linkReg ⟨_, sp, aligned⟩
    (node_id_valid entry) (slot_id_valid entry fit) (lookup_id_valid entry)
    (fun _ inside => inside.elim (fun yes => .inr (.inr (.inl (node_id_contains yes))))
      (fun other => .inr (.inr (.inr (.inl (other.elim (slot_id_inside entry fit) lookup_id_inside))))))
  obtain ⟨u, events, call, _⟩ := (checked.closer.termination (view p before) before grant).1
  have done := call.2
  have linkValue : link before = resumePC base 92 := by
    unfold link
    rw [show before.regs.get? .x1 = some (resumePC base 92) from linkReg]
    rfl
  change u.regs.get? .PC = some (link before) at done
  rw [linkValue] at done
  have nonstop : childPC base .closer ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .closer, child_code_listed base .closer, ?_⟩
    change (childPC base .closer).toNat ≤ (childPC base .closer).toNat ∧
      (childPC base .closer).toNat < (childPC base .closer).toNat + 60
    omega
  have step : Replay base (link s) before (events.map closerAccess) u := by
    have joined := Replay.child .closer 92 (by decide +kernel) pc nonstop linkReg (.closer call) done (.done u)
    simpa only [List.append_nil] using joined
  obtain ⟨returned, kept⟩ := closer_returns (base := base) checked grant (.closer call)
  have known : KnownTable p s before := state.table.same mem
  refine ⟨before, u, events, grant, call, frame, known, pc, linkReg, a0, a1, a2,
    ⟨⟨frame_closer frame kept, done, (kept.registers .x2 rfl).trans sp⟩,
      state.spills.same (kept.memory.trans mem), known.same kept.memory, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (kept.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans state.lookupReg)
  · exact (kept.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans state.nodeReg)
  · exact (kept.registers .x19 rfl).trans ((untouched .x19 (by decide) (by decide) (by decide)).trans state.indexReg)
  · exact (kept.registers .x20 rfl).trans ((untouched .x20 (by decide) (by decide) (by decide)).trans state.countReg)
  · change u.regs.get? .x10 = some (Discv5.Requirements.Closer.RISCV64.referenceResult (view p before) before) at returned
    rw [public_linked_closer_result entry known frame fit a0 a1 a2] at returned
    exact returned
  · have edgeShape : observation atCall base 36 = observation s base 36 := rfl
    simpa [edgeShape, List.append_assoc] using (setup.append edge).append step

theorem closer_public_inputs {p q : Placement} {s t a b : Machine} {base : Address} {i : Nat}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (inside : i < count p s s) (frameA : Frame p s a) (frameB : Frame q t b)
    (tableA : KnownTable p s a) (tableB : KnownTable q t b)
    (pcA : a.regs.get? .PC = some (childPC base .closer)) (pcB : b.regs.get? .PC = some (childPC base .closer))
    (linkA : a.regs.get? .x1 = some (resumePC base 92)) (linkB : b.regs.get? .x1 = some (resumePC base 92))
    (leftA : a.regs.get? .x10 = some (node s)) (leftB : b.regs.get? .x10 = some (node t))
    (rightA : a.regs.get? .x11 = some (slot s i)) (rightB : b.regs.get? .x11 = some (slot t i))
    (targetA : a.regs.get? .x12 = some (lookup s)) (targetB : b.regs.get? .x12 = some (lookup t)) :
    Discv5.Requirements.Closer.RISCV64.PublicEq (view p a) (view q b) a b := by
  have fitA : i < capacity := Nat.lt_of_lt_of_le inside first.countLimit
  have fitB : i < capacity := fitA
  have slots : slot s i = slot t i := by simp [slot, pub.lookupAddress]
  unfold Discv5.Requirements.Closer.RISCV64.PublicEq
  simp only [Discv5.Model.Closer.RISCV64.pc, Discv5.Model.Closer.RISCV64.left,
    Discv5.Model.Closer.RISCV64.right, Discv5.Model.Closer.RISCV64.target,
    Discv5.Model.Closer.RISCV64.link, pcA, pcB, leftA, leftB, rightA, rightB,
    targetA, targetB, linkA, linkB, Option.getD_some, pub.nodeAddress, pub.lookupAddress, slots,
    true_and]
  intro j fits
  constructor
  · have inA := node_id_contains (offset_in_region (node_id_valid first) fits)
    have inB := node_id_contains (offset_in_region (node_id_valid second) fits)
    have byteA := frameA.inputByte first (.inr (.inr (.inl inA))) (fun own => (first.stableSeparate _ own).2.2 inA)
    have byteB := frameB.inputByte second (.inr (.inr (.inl inB))) (fun own => (second.stableSeparate _ own).2.2 inB)
    rw [← pub.nodeAddress] at byteB ⊢
    rw [byteA, byteB]
    simpa [← pub.nodeAddress] using (identifier_bytes.mp pub.incomingId) j fits
  · have byteA := tableA _ (slot_id_inside first fitA (offset_in_region (slot_id_valid first fitA) fits))
    have byteB := tableB _ (slot_id_inside second fitB (offset_in_region (slot_id_valid second fitB) fits))
    rw [← slots] at byteB ⊢
    rw [byteA, byteB]
    simpa [← slots] using (identifier_bytes.mp (pub.candidates i inside)) j fits

private theorem public_scan_cursor_jump {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {first last : SiteIndex} (start : ScanCursor p s base first i t)
    (cursor : Cursor p s base last (jumpTo t (sitePC base last))) :
    ScanCursor p s base last i (jumpTo t (sitePC base last)) := by
  refine ⟨cursor, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.countReg

theorem public_scan_end {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (same : i = count p s s) :
    ∃ u, Replay base (link s) t [observation s base 29] u ∧ ScanCursor p s base 40 i u := by
  have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 (count p s s)).toNat)
      else decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
    subst i
    simp
  obtain ⟨step, cursor⟩ :=
    start.cursor.orderAt (j := (40 : SiteIndex)) entry .x19 .x20 _ _ false true 32
      (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
      (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl test rfl
  exact ⟨_, by simpa [observation, observe, siteAt, sites] using step, public_scan_cursor_jump start cursor⟩

theorem public_scan_hit {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = true) :
    ∃ u, Replay base (link s) t [observation s base 37] u ∧ ScanCursor p s base 40 i u := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (40 : SiteIndex)) entry .x10 (closerBit p s i) false true 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  exact ⟨_, by simpa [observation, observe, siteAt, sites] using step, public_scan_cursor_jump start cursor⟩

theorem public_scan_miss {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = false) :
    ∃ u, Replay base (link s) t [observation s base 37, observation s base 38, observation s base 39] u ∧ ScanCursor p s base 29 (i + 1) u := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (38 : SiteIndex)) entry .x10 (closerBit p s i) false false 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  have moved := public_scan_cursor_jump start cursor
  obtain ⟨add, next⟩ :=
    cursor.addAt (j := (39 : SiteIndex)) entry .x19 .x19 (BitVec.ofNat 64 i) 1
      (by simpa [prepared, Gpr.read, read_put_other] using moved.indexReg) rfl rfl
  obtain ⟨back, done⟩ := next.jumpAt (j := (29 : SiteIndex)) entry (-30) rfl rfl
  refine ⟨_, ?_,
    ⟨done, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩⟩
  · simpa [observation, observe, siteAt, sites, List.append_assoc] using (step.append add).append back
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simp [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other, read_put]
    exact (BitVec.ofNat_add ..).symm
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg

/-- Two ordering scans with the same public inputs retire the same accesses. -/
theorem public_scan_order {p q : Placement} {s t : Machine} {base : Address}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (checked : Checked) (i fuel : Nat) (a b : Machine)
    (startA : ScanCursor p s base 29 i a) (startB : ScanCursor q t base 29 i b)
    (remaining : i + fuel = count p s s) :
    ∃ trace outA outB, Replay base (link s) a trace outA ∧ Replay base (link t) b trace outB ∧
      ScanCursor p s base 40 (remainingPosition p s i fuel) outA ∧
      ScanCursor q t base 40 (remainingPosition p s i fuel) outB := by
  induction fuel generalizing i a b with
  | zero =>
    obtain ⟨outA, runA, cursorA⟩ := public_scan_end first startA (by omega)
    obtain ⟨outB, runB, cursorB⟩ := public_scan_end second startB (by rw [← pub.countEq]; omega)
    have same : observation s base 29 = observation t base 29 := rfl
    rw [← same] at runB
    exact ⟨_, outA, outB, runA, runB, by simpa [remainingPosition] using cursorA,
      by simpa [remainingPosition] using cursorB⟩
  | succ fuel ih =>
    have inside : i < count p s s := by omega
    have insideB : i < count q t t := by rw [← pub.countEq]; exact inside
    obtain ⟨beforeA, afterA, eventsA, entryA, callA, frameA, tableA, pcA, linkA, leftA, rightA, targetA, cursorA, retA, runA⟩ :=
      closer_public_witness first checked startA inside
    obtain ⟨beforeB, afterB, eventsB, entryB, callB, frameB, tableB, pcB, linkB, leftB, rightB, targetB, cursorB, retB, runB⟩ :=
      closer_public_witness second checked startB insideB
    have inputEq := closer_public_inputs first second pub inside frameA frameB tableA tableB pcA pcB linkA linkB leftA leftB rightA rightB targetA targetB
    have eventsEq := checked.closer.publicTrace (view p beforeA) (view q beforeB) beforeA beforeB afterA afterB eventsA eventsB entryA entryB inputEq callA callB
    have setupEq : scanSetupTrace s base = scanSetupTrace t base := rfl
    have callEq : observation s base 36 = observation t base 36 := rfl
    rw [← setupEq, ← callEq, ← eventsEq] at runB
    have decisionEq := nearer_at_public pub inside
    cases decision : nearerAt p s i with
    | true =>
      have decisionB : nearerAt q t i = true := decisionEq.symm.trans decision
      obtain ⟨endA, hitA, outA⟩ := public_scan_hit first cursorA retA decision
      obtain ⟨endB, hitB, outB⟩ := public_scan_hit second cursorB retB decisionB
      have same : observation s base 37 = observation t base 37 := rfl
      rw [← same] at hitB
      exact ⟨_, endA, endB, runA.append hitA, runB.append hitB,
        by simpa [remainingPosition, List.range'_succ, decision] using outA,
        by simpa [remainingPosition, List.range'_succ, decision] using outB⟩
    | false =>
      have decisionB : nearerAt q t i = false := decisionEq.symm.trans decision
      obtain ⟨nextA, missA, cursorA⟩ := public_scan_miss first cursorA retA decision
      obtain ⟨nextB, missB, cursorB⟩ := public_scan_miss second cursorB retB decisionB
      have e37 : observation s base 37 = observation t base 37 := rfl
      have e38 : observation s base 38 = observation t base 38 := rfl
      have e39 : observation s base 39 = observation t base 39 := rfl
      rw [← e37, ← e38, ← e39] at missB
      obtain ⟨tail, endA, endB, tailA, tailB, outA, outB⟩ := ih (i+1) nextA nextB cursorA cursorB (by omega)
      have index : remainingPosition p s i (fuel+1) = remainingPosition p s (i+1) fuel := by
        simp [remainingPosition, List.range'_succ, decision]
        omega
      exact ⟨_, endA, endB, (runA.append missA).append tailA, (runB.append missB).append tailB,
        index.symm ▸ outA, index.symm ▸ outB⟩

def scanStartTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 26,
   ⟨sitePC base 27, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 27) (siteAt 27).encoding,
     some (countAddress s, 8), none⟩, observation s base 28]

theorem scan_start_public_witness {p : Placement} {s before t : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 26 t) (spills : SpillIntact p s t)
    (x9 : t.regs.get? .x9 = some (lookup s)) (x18 : t.regs.get? .x18 = some (node s))
    (table : KnownTable p s t) (memory : before.mem = (spillMemory p s 13).mem)
    (lookupReg : before.regs.get? .x10 = some (lookup s)) (nodeReg : before.regs.get? .x11 = some (node s))
    (ret : Discv5.CandidateFind.RISCV64.Returned p before t)
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false) :
    ∃ u, Replay base (link s) t (scanStartTrace s base) u ∧ ScanCursor p s base 29 0 u := by
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg ret
  have branchTest : ((v == 0#64) == false) = false := by
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 t) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  let a := jumpTo t (sitePC base 27)
  obtain ⟨branchRun, ca⟩ :=
    cursor.branchAt (j := (27 : SiteIndex)) entry .x10 v false false 140 known rfl branchTest rfl
  have reads (k : Nat) (fit : k < 8) : Readable p s (lookup s + (48#12).signExtend 64 + BitVec.ofNat 64 k) :=
    .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry k fit)))))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨read, cb⟩ :=
    ca.loadAt (j := (28 : SiteIndex)) entry .x9 .x20 (lookup s) 48
      (by simpa [prepared, Gpr.read, jumpTo, read_put_other] using x9) reads aligned rfl rfl
  obtain ⟨clear, cc⟩ := cb.addAt (j := (29 : SiteIndex)) entry .x19 .zero 0 0 rfl rfl rfl
  have bytes : mappedBytes (view p a) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) :=
    count_word entry (KnownTable.same table rfl)
  have access27 : observation a base 27 =
      ⟨sitePC base 27, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 27) (siteAt 27).encoding,
        some (countAddress s, 8), none⟩ := by
    change Access.mk _ _ (some ((a.regs.get? .x9).getD 0 + (48#12).signExtend 64, 8)) none = _
    simp [a, jumpTo, read_put_other, x9, countAddress]
  dsimp only [a] at access27
  have ev26 : observation t base 26 = observation s base 26 := rfl
  have ev28 (m : Machine) : observation m base 28 = observation s base 28 := rfl
  refine ⟨_, ?_,
    ⟨cc, spills.same rfl, KnownTable.same table rfl, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [scanStartTrace, access27, ev26, ev28, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using (branchRun.append read).append clear
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x9
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x18
  · simp [Gpr.write, writeAdvance, read_put_other, read_put]
  · change _ = some (BitVec.ofNat 64 (count p s s))
    simp [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
    exact bytes


theorem public_capacity_reject {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 40 i t)
    (within : i ≤ count p s s) (full : capacity ≤ i) :
    ∃ u, Replay base (link s) t [observation s base 40, observation s base 41] u ∧
      Cursor p s base 72 u ∧ SpillIntact p s u := by
  have fits : i ≤ capacity := Nat.le_trans within entry.countLimit
  have toNatI := bitvec_index fits
  obtain ⟨load, testCursor⟩ := start.cursor.addAt (j := (41 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let at41 := writeAdvance base 40 t .x17 (0 + (16#12).signExtend 64) (sitePC base 41)
  have limitKnown : Gpr.x17.read (prepared base 41 at41) = some 16 := by
    simp [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have indexKnown : Gpr.x19.read (prepared base 41 at41) = some (BitVec.ofNat 64 i) := by
    simpa [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg
  have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
      else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
    change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = true
    rw [toNatI]
    exact decide_eq_true full
  obtain ⟨gate, out⟩ := testCursor.orderAt (j := (72 : SiteIndex)) entry .x19 .x17 _ _ false true 98
    indexKnown limitKnown rfl test rfl
  refine ⟨_, ?_, out, start.spills.same rfl⟩
  simpa [observation, observe, siteAt, sites, List.append_assoc] using load.append gate

theorem public_reject_finish {p : Placement} {s current : Machine} {base : Address}
    (entry : Entry p s base) (cursor : Cursor p s base 72 current) (spilled : SpillIntact p s current) :
    ∃ start final, start.regs.get? .x2 = some (callerStack s).base ∧
      Replay base (link s) current
        ([observation s base 72] ++ restoresTrace s start base 13 (by decide) ++
          [observation s base 86, observation s base 87]) final ∧ final.regs.get? .PC = some (link s) := by
  let start := writeAdvance base 72 current .x10 (0#64 + (0#12).signExtend 64) (sitePC base 73)
  obtain ⟨zero, zeroDone⟩ := cursor.addAt (j := (73 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  have intact : SpillIntact p s start := spilled.same (rfl : start.mem = current.mem)
  obtain ⟨final, rest, pc⟩ := restore_complete_witness entry zeroDone.frame zeroDone.pc zeroDone.stack intact
  have ev72 : observation current base 72 = observation s base 72 := rfl
  exact ⟨start, final, zeroDone.stack, by simpa only [List.append_assoc, List.cons_append, List.nil_append, ev72] using zero.append rest, pc⟩

theorem completed_public_trace_full {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false)
    (full : capacity ≤ remainingPosition p s 0 (count p s s))
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    trace = otherTrace := by
  have distinctB : identifier (view q t) (localId q t) ≠ identifier (view q t) (node t) := by
    rw [← pub.localId, ← pub.incomingId]
    exact distinct
  have freshB : alreadyKnown (readNode (view q t) (node t)) (active q t t) = false := by
    have sameKnown : alreadyKnown (readNode (view p s) (node s)) (active p s s) =
        alreadyKnown (readNode (view q t) (node t)) (active q t t) := by
      rw [known_by_ids, known_by_ids, candidate_ids_public pub]
      simp only [readNode]
      rw [pub.incomingId]
    exact sameKnown.symm.trans fresh
  obtain ⟨eqA, eqFinalA, beforeA, outA, a, x, eqEntryA, eqCallA, eqPcA, eqLinkA, eqLeftA, eqRightA, eqCountA,
    entryA, callA, frameA, memA, argA, nodeA, spA, linkA, cursorA, spilledA, x9A, x18A, tableA, resultA, runA⟩ := first_find_witness first distinct
  obtain ⟨eqB, eqFinalB, beforeB, outB, b, y, eqEntryB, eqCallB, eqPcB, eqLinkB, eqLeftB, eqRightB, eqCountB,
    entryB, callB, frameB, memB, argB, nodeB, spB, linkB, cursorB, spilledB, x9B, x18B, tableB, resultB, runB⟩ := first_find_witness second distinctB
  have equalPublic : Discv5.Requirements.ByteEqual.RISCV64.PublicEq eqA eqB := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.PublicEq,
      Discv5.Model.ByteEqual.RISCV64.pc, Discv5.Model.ByteEqual.RISCV64.left,
      Discv5.Model.ByteEqual.RISCV64.right, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.remaining, Discv5.Model.ByteEqual.RISCV64.link,
      eqPcA, eqPcB, eqLinkA, eqLinkB, eqLeftA, eqLeftB, eqRightA, eqRightB,
      eqCountA, eqCountB, pub.localAddress, pub.nodeAddress]
  have equalEvents := checked_callees.compare.publicTrace (view p eqA) (view q eqB) eqA eqB eqFinalA eqFinalB a b
    eqEntryA eqEntryB equalPublic eqCallA eqCallB
  have findPublic := find_public_inputs first second pub frameA frameB memA memB argA argB nodeA nodeB spA spB linkA linkB
  have findEvents := checked_callees.find.publicTrace p q beforeA beforeB (childPC base .find) outA outB x y
    entryA entryB findPublic callA callB
  obtain ⟨scanA, setupA, scanCursorA⟩ := scan_start_public_witness first cursorA spilledA x9A x18A tableA memA argA nodeA resultA fresh
  obtain ⟨scanB, setupB, scanCursorB⟩ := scan_start_public_witness second cursorB spilledB x9B x18B tableB memB argB nodeB resultB freshB
  have setupEq : scanStartTrace s base = scanStartTrace t base := by
    have ev26 : observation s base 26 = observation t base 26 := rfl
    have ev28 : observation s base 28 = observation t base 28 := rfl
    simp only [scanStartTrace, ev26, ev28, countAddress, pub.lookupAddress]
  rw [← setupEq] at setupB
  obtain ⟨scanTrace, orderedA, orderedB, orderA, orderB, nextA, nextB⟩ :=
    public_scan_order first second pub checked_callees 0 (count p s s) scanA scanB scanCursorA scanCursorB (by omega)
  have within : remainingPosition p s 0 (count p s s) ≤ count p s s := by
    rw [position_model, ← active_length p s s]
    exact position_bound _ _ _
  obtain ⟨gateA, gateRunA, exitA, spillA⟩ := public_capacity_reject first nextA within full
  obtain ⟨gateB, gateRunB, exitB, spillB⟩ := public_capacity_reject second nextB (by rw [← pub.countEq]; exact within) full
  have ev40 : observation s base 40 = observation t base 40 := rfl
  have ev41 : observation s base 41 = observation t base 41 := rfl
  rw [← ev40, ← ev41] at gateRunB
  obtain ⟨startA, endA, stackA, tailA, doneA⟩ := public_reject_finish first exitA spillA
  obtain ⟨startB, endB, stackB, tailB, doneB⟩ := public_reject_finish second exitB spillB
  obtain ⟨shapeA, _⟩ := replay_trace_unique first left.1 left.2 ((((runA.append setupA).append orderA).append gateRunA).append tailA) doneA
  obtain ⟨shapeB, _⟩ := replay_trace_unique second right.1 right.2 ((((runB.append setupB).append orderB).append gateRunB).append tailB) doneB
  rw [shapeA, shapeB, spills_trace_public pub, setup_trace_public pub,
    setup_register_event_public s t base 21 (by decide),
    setup_register_event_public s t base 22 (by decide),
    setup_register_event_public s t base 23 (by decide),
    setup_register_event_public s t base 24 (by decide),
    setup_register_event_public s t base 25 (by decide), equalEvents, findEvents,
    restores_trace_public pub stackA stackB]
  rfl

private theorem candidate_copy_canonical_trace {layout : Discv5.Copy.RISCV64.Placement} {base : Address} {s t : Machine}
    {events : List Discv5.Copy.RISCV64.Access} (entry : Discv5.Copy.RISCV64.Entry layout base s)
    (called : Discv5.Copy.RISCV64.Call base s t events) :
    events = Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s) := by
  have index {r : Region} (valid : r.Valid) {i : Nat} (fit : i < r.size) :
      r.Contains (r.base + BitVec.ofNat 64 i) := by
    have bounds : r.base.toNat + r.size ≤ 2^64 := valid
    unfold Region.Contains
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
    omega
  have countKnown : s.regs.get? .x12 = some (BitVec.ofNat 64 (Discv5.Copy.RISCV64.output s).size) := by
    rw [Discv5.Copy.RISCV64.output, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact entry.lengthRegister
  obtain ⟨replay, _, returned, _⟩ := Discv5.Copy.RISCV64.loop_fetched entry.ram
    (Discv5.Copy.RISCV64.Kept.refl s) (RAMFrame.refl _ _) entry.loaded entry.codeAligned entry.imageFit
    entry.atEntry entry.outputRegister entry.sourceRegister entry.linkRegister entry.linkAligned
    (Discv5.Copy.RISCV64.output s).size (Discv5.Copy.RISCV64.count s).isLt countKnown
    (fun _ => index entry.outputFit) (fun _ => index entry.inputFit)
  have first : ∀ event ∈ Discv5.Copy.RISCV64.publicTrace base (Discv5.Copy.RISCV64.output s).size
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s), event.pc ≠ Discv5.Copy.RISCV64.link s := by
    intro event seen equal
    obtain ⟨i, fits, atPC⟩ := Discv5.Copy.RISCV64.trace_pcs seen
    apply entry.returnOutside
    rw [← equal, atPC]
    exact index entry.imageFit fits
  exact (Discv5.Copy.RISCV64.retires_first_unique called.retires replay.forget called.returns
    returned called.first first).2


private theorem public_inputBytes_byte {p : Placement} {s : Machine} {a : Address} {n j : Nat} (h : j < n) :
    (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a)[j]? = some ((view p s).byteAt (a + BitVec.ofNat 64 j)) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes]; rfl
    | succ j =>
      rw [Discv5.Copy.RISCV64.inputBytes, List.getElem?_cons_succ, ih (by omega)]
      rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1+j) from address_offset a 1 j,
        Nat.add_comm 1 j]


theorem run_copy_canonical {p : Placement} {s before : Machine} {base src dst : Address} {offset n : Nat}
    (entry : Entry p s base) (checked : Checked) (frame : Frame p s before)
    (linked : (offset, Callee.copy) ∈ calls)
    (atPC : before.regs.get? .PC = some (childPC base .copy))
    (toReg : before.regs.get? .x10 = some dst) (fromReg : before.regs.get? .x11 = some src)
    (lengthReg : before.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (returnReg : before.regs.get? .x1 = some (resumePC base offset))
    (stack : before.regs.get? .x2 = some (callerStack s).base)
    (width : n < 2^64) (srcFit : (⟨src, n⟩ : Region).Valid) (dstFit : (⟨dst, n⟩ : Region).Valid)
    (disjoint : (⟨src, n⟩ : Region).Disjoint ⟨dst, n⟩)
    (reads : ∀ a, (⟨src, n⟩ : Region).Contains a → Readable p s a)
    (writes : ∀ a, (⟨dst, n⟩ : Region).Contains a → (tableLoan s).Contains a) :
    ∃ after, Replay base (link s) before
      ((Discv5.Copy.RISCV64.publicTrace (childPC base .copy) n dst src).map copyAccess) after ∧
      after.regs.get? .PC = some (resumePC base offset) ∧ CopyEffect p s before after src dst n := by
  have alignment : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := copy_entry entry frame linked atPC toReg fromReg lengthReg returnReg ⟨_, stack, alignment⟩
    width srcFit dstFit disjoint reads (fun a ha => .inr (.inr (writes a ha)))
  obtain ⟨after, trace, call, done⟩ := child_terminates (base := base) checked .copy p child
  have continuation : link before = resumePC base offset := by
    simp [link, returnReg]
  rw [continuation] at done
  have nonstop : childPC base .copy ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .copy, child_code_listed base .copy, ?_⟩
    change (childPC base .copy).toNat ≤ (childPC base .copy).toNat ∧
      (childPC base .copy).toNat < (childPC base .copy).toNat + 20
    omega
  have run : Replay base (link s) before trace after := by
    have joined := Replay.child .copy offset linked atPC nonstop returnReg call done (.done after)
    simpa only [List.append_nil] using joined
  obtain ⟨copied, kept, sp, outside, metadata⟩ := copy_returns checked child call
  have pointer : Discv5.Copy.RISCV64.pointer before = dst := by simp [Discv5.Copy.RISCV64.pointer, toReg]
  have source : Discv5.Copy.RISCV64.sourcePointer before = src := by simp [Discv5.Copy.RISCV64.sourcePointer, fromReg]
  have size : (Discv5.Copy.RISCV64.count before).toNat = n := by
    simp [Discv5.Copy.RISCV64.count, lengthReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
  have outputSize : (Discv5.Copy.RISCV64.output before).size = n := size
  have inputSize : (Discv5.Copy.RISCV64.input before).size = n := size
  have exactBytes : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) after n dst =
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) before n src := by
    unfold Discv5.Copy.RISCV64.disclosed at copied
    rwa [pointer, source, outputSize, inputSize] at copied
  have inTable : ∀ j < (Discv5.Copy.RISCV64.output before).size,
      Writable s (Discv5.Copy.RISCV64.pointer before + BitVec.ofNat 64 j) := by
    rw [pointer, outputSize]
    exact fun j fit => .inr (.inr (writes _ (offset_in_region dstFit fit)))
  have shape : trace = (Discv5.Copy.RISCV64.publicTrace (childPC base .copy) n dst src).map copyAccess := by
    cases call with
    | copy called =>
      have eq := candidate_copy_canonical_trace child called
      rw [eq, outputSize, pointer, source]
  refine ⟨after, shape ▸ run, done, ⟨frame.copy kept metadata inTable outside, sp, kept.protectedRegisters, ?_, ?_⟩⟩
  · intro j fit
    have same := congrArg (fun bytes : List (BitVec 8) => bytes[j]?) exactBytes
    dsimp only at same
    rw [public_inputBytes_byte fit, public_inputBytes_byte fit] at same
    exact Option.some.inj same
  · intro a external legal
    apply outside
    rintro ⟨j, fits, alias⟩
    rw [outputSize] at fits
    rw [pointer] at alias
    have covered : (⟨dst, n⟩ : Region).Contains (dst + BitVec.ofNat 64 j) := offset_in_region dstFit fits
    have apart : dst + BitVec.ofNat 64 j ≠ a := by
      intro same
      exact external (same ▸ covered)
    exact entry.platform.backingSeparate _ _ apart (.inr (.inr (writes _ covered))) legal
      (BitVec.eq_of_toNat_eq alias.symm)


def shiftRoundTrace (s : Machine) (base : Address) (j : Nat) : List Access :=
  [observation s base 45, observation s base 46, observation s base 47,
   observation s base 48, observation s base 49, observation s base 50,
   observation s base 51, observation s base 52, observation s base 53] ++
   (Discv5.Copy.RISCV64.publicTrace (childPC base .copy) 112 (slot s j) (slot s (j - 1))).map copyAccess ++
   [observation s base 54]

private theorem public_dec_index {j : Nat} (positive : 0 < j) :
    BitVec.ofNat 64 j + (-1#12).signExtend 64 = BitVec.ofNat 64 (j - 1) := by
  have step : BitVec.ofNat 64 j = BitVec.ofNat 64 (j - 1) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  rw [step, BitVec.add_assoc]
  exact BitVec.add_zero _


theorem shift_step_public {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 45 i j t) (more : i < j) (fit : j < capacity) :
    ∃ u, Replay base (link s) t (shiftRoundTrace s base j) u ∧ ShiftRegisters p s base 45 i (j - 1) u ∧
      (∀ a, ¬(⟨slot s j,112⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  let index := BitVec.ofNat 64 i
  let current := BitVec.ofNat 64 j
  let previous := BitVec.ofNat 64 (j - 1)
  have previousFit : j - 1 < capacity := by omega
  have branchTest : (if false then decide (index.toNat < current.toNat)
      else decide (current.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 j).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [bitvec_index (by omega : j ≤ capacity), bitvec_index (by omega : i ≤ capacity)]
    exact decide_eq_false (Nat.not_le_of_lt more)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (46 : SiteIndex)) entry .x19 .x20 index current false false 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (47 : SiteIndex)) entry .x20 .x20 current (-1)
    (by simpa [prepared, Gpr.read, jumpTo, read_put_other] using start.nextReg) rfl rfl
  obtain ⟨c, cc⟩ := cb.addAt (j := (48 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  have dec : current + (-1#12).signExtend 64 = previous := public_dec_index (by omega)
  obtain ⟨d, cd⟩ := cc.multiplyAt (j := (49 : SiteIndex)) entry .x11 .x20 .x17 previous 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put] using congrArg some dec)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (50 : SiteIndex)) entry .x11 .x11 .x9
      (BitVec.ofNat 64 ((j - 1) * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, previous, scale_product _ previousFit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨f, cf⟩ := ce.addAt (j := (51 : SiteIndex)) entry .x11 .x11
      (BitVec.ofNat 64 ((j - 1) * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (52 : SiteIndex)) entry .x10 .x11 (slot s (j - 1)) 112
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]) rfl rfl
  obtain ⟨h, ch⟩ := cg.addAt (j := (53 : SiteIndex)) entry .x12 .zero 0 112 rfl rfl rfl
  obtain ⟨edge, frame, pc, returnReg, _⟩ := enter_child entry ch.frame 53 .copy ch.pc (-10416)
    rfl rfl rfl (child_halfword entry .copy)
  have sourceSame : j - 1 + 1 = j := by omega
  let t46 := jumpTo t (sitePC base 46)
  let t47 := writeAdvance base 46 t46 .x20 (current + (-1#12).signExtend 64) (sitePC base 47)
  let t48 := writeAdvance base 47 t47 .x17 (0 + (112#12).signExtend 64) (sitePC base 48)
  let t49 := writeAdvance base 48 t48 .x11
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 previous 112#64 lowProduct.result_part) (sitePC base 49)
  let t50 := writeAdvance base 49 t49 .x11 (BitVec.ofNat 64 ((j - 1) * 112) + lookup s) (sitePC base 50)
  let t51 := writeAdvance base 50 t50 .x11 ((BitVec.ofNat 64 ((j - 1) * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 51)
  let t52 := writeAdvance base 51 t51 .x10 (slot s (j - 1) + (112#12).signExtend 64) (sitePC base 52)
  let t53 := writeAdvance base 52 t52 .x12 (0 + (112#12).signExtend 64) (sitePC base 53)
  let copyStart := enterChild base 144 .copy t53
  have gotDst : copyStart.regs.get? .x10 = some (slot s j) := by
    simp [copyStart, t53, t52, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, slot_succ, sourceSame]
  have gotSrc : copyStart.regs.get? .x11 = some (slot s (j - 1)) := by
    simp [copyStart, t53, t52, t51, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  have gotLen : copyStart.regs.get? .x12 = some (BitVec.ofNat 64 112) := by
    simp [copyStart, t53, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have gotSp : copyStart.regs.get? .x2 = some (callerStack s).base := by
    simpa [copyStart, enterChild, read_put_other] using ch.stack
  obtain ⟨u, call, at54, copied⟩ :=
    run_copy_canonical entry checked frame (by decide +kernel : (144, Callee.copy) ∈ calls)
      pc gotDst gotSrc gotLen returnReg gotSp (by decide) (slot_valid entry previousFit) (slot_valid entry fit)
      (slot_disjoint entry previousFit fit (by omega))
      (fun a own => .inr (.inr (.inr (.inl (table_within_lookup entry (slot_in_table entry previousFit own))))))
      (fun a own => slot_in_table entry fit own)
  have after : Cursor p s base 54 u := ⟨copied.frame, at54, copied.stack.trans gotSp⟩
  obtain ⟨back, out⟩ := after.jumpAt (j := (45 : SiteIndex)) entry (-32) rfl rfl
  have readBack (r : Register) (stays : Discv5.Copy.RISCV64.WritableRegister r = false)
      (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (jumpTo u (sitePC base 45)).regs.get? r = copyStart.regs.get? r :=
    (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ next).trans (copied.registers r stays))
  have prefixRun := ((((((a.append b).append c).append d).append e).append f).append g).append h
  have ev45 (m : Machine) : observation m base 45 = observation s base 45 := rfl
  have ev46 (m : Machine) : observation m base 46 = observation s base 46 := rfl
  have ev47 (m : Machine) : observation m base 47 = observation s base 47 := rfl
  have ev48 (m : Machine) : observation m base 48 = observation s base 48 := rfl
  have ev49 (m : Machine) : observation m base 49 = observation s base 49 := rfl
  have ev50 (m : Machine) : observation m base 50 = observation s base 50 := rfl
  have ev51 (m : Machine) : observation m base 51 = observation s base 51 := rfl
  have ev52 (m : Machine) : observation m base 52 = observation s base 52 := rfl
  have ev53 (m : Machine) : observation m base 53 = observation s base 53 := rfl
  have ev54 (m : Machine) : observation m base 54 = observation s base 54 := rfl
  refine ⟨_, ?_, ⟨out, ?_, ?_, ?_, ?_, ?_⟩, copied.outside⟩
  · simpa only [shiftRoundTrace, prefixRun, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      ev45, ev46, ev47, ev48, ev49, ev50, ev51, ev52, ev53, ev54] using ((prefixRun.append edge).append call).append back
  · exact (copied.keepSpills entry (fun a own => slot_in_table entry fit own) (start.spills.same rfl)).same rfl
  · rw [readBack .x9 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
  · rw [readBack .x18 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
  · rw [readBack .x19 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
  · rw [readBack .x20 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put, previous]
      using congrArg some dec


theorem shift_end_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ShiftRegisters p s base 45 i i t) :
    ∃ u, Replay base (link s) t [observation s base 45] u ∧ ShiftRegisters p s base 55 i i u ∧ u.mem = t.mem := by
  let index := BitVec.ofNat 64 i
  have test : (if false then decide (index.toNat < index.toNat) else decide (index.toNat ≤ index.toNat)) = true := by
    simp
  obtain ⟨run, cursor⟩ := start.cursor.orderAt (j := (55 : SiteIndex)) entry .x19 .x20 index index false true 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl test rfl
  have event : observation t base 45 = observation s base 45 := rfl
  refine ⟨_, by simpa only [event] using run, ⟨cursor, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.nextReg

def shiftLoopTrace (s : Machine) (base : Address) (j : Nat) : Nat → List Access
  | 0 => [observation s base 45]
  | fuel + 1 => shiftRoundTrace s base j ++ shiftLoopTrace s base (j - 1) fuel

theorem shift_loop_public {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i j t)
    (within : i ≤ j) (fit : j < capacity) :
    ∃ u, Replay base (link s) t (shiftLoopTrace s base j (j - i)) u ∧ ShiftRegisters p s base 55 i i u ∧
      (∀ a, (∀ k, i < k → k ≤ j → ¬(⟨slot s k,112⟩ : Region).Contains a) →
        (Readable p s a ∨ Writable s a) → u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  induction eqFuel : j - i generalizing j t with
  | zero =>
    have same : j = i := by omega
    subst j
    obtain ⟨u, run, out, mem⟩ := shift_end_public entry start
    refine ⟨u, by simpa [shiftLoopTrace] using run, out, ?_⟩
    intro a _ _
    rw [mem]
  | succ fuel ih =>
    have more : i < j := by omega
    obtain ⟨next, first, cursor, frame⟩ := shift_step_public entry checked start more fit
    have remaining : (j - 1) - i = fuel := by omega
    obtain ⟨out, tail, done, unchanged⟩ := ih cursor (by omega) (by omega) remaining
    refine ⟨out, by simpa [shiftLoopTrace, eqFuel] using first.append tail, done, ?_⟩
    intro a outside legal
    exact (unchanged a (fun k lo hi => outside k lo (by omega)) legal).trans
      (frame a (outside j (by omega) (by omega)) legal)

theorem shift_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (j fuel : Nat) : shiftLoopTrace s base j fuel = shiftLoopTrace t base j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    have slotEq (k : Nat) : slot s k = slot t k := by simp [slot, pub.lookupAddress]
    have round : shiftRoundTrace s base j = shiftRoundTrace t base j := by
      simp only [shiftRoundTrace, slotEq]
      rfl
    simp only [shiftLoopTrace, round, ih]


def capacityActiveTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [observation s base 40, observation s base 41, observation s base 42, observation s base 43] ++
    if count p s s = capacity then [observation s base 44] else []

theorem capacity_active_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 40 i t)
    (within : i ≤ count p s s) (allow : i < capacity) :
    ∃ u, Replay base (link s) t (capacityActiveTrace p s base) u ∧
      ShiftRegisters p s base 45 i (shiftTop p s) u ∧ KnownTable p s u := by
  have bound := entry.countLimit
  have fits : i ≤ capacity := Nat.le_trans within bound
  have toNatI := bitvec_index fits
  have toNatN := bitvec_count entry
  obtain ⟨load, testCursor⟩ := start.cursor.addAt (j := (41 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let at41 := writeAdvance base 40 t .x17 (0 + (16#12).signExtend 64) (sitePC base 41)
  have limitKnown : Gpr.x17.read (prepared base 41 at41) = some 16 := by
    simp [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have indexKnown : Gpr.x19.read (prepared base 41 at41) = some (BitVec.ofNat 64 i) := by
    simpa [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg
  have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
      else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = false := by
    change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [toNatI]
    exact decide_eq_false (Nat.not_le_of_lt allow)
  obtain ⟨gate, active⟩ := testCursor.orderAt (j := (42 : SiteIndex)) entry .x19 .x17 _ _ false false 98
    indexKnown limitKnown rfl test rfl
  obtain ⟨limit, next⟩ := active.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let at43 := writeAdvance base 42 (jumpTo at41 (sitePC base 42)) .x17
    (0 + (16#12).signExtend 64) (sitePC base 43)
  have loadedCount : Gpr.x20.read (prepared base 43 at43) = some (BitVec.ofNat 64 (count p s s)) := by
    simpa [at43, at41, prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg
  by_cases full : count p s s = capacity
  · have testCount : (if true then decide ((BitVec.ofNat 64 (count p s s)).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 (count p s s)).toNat)) = false := by
      change decide ((BitVec.ofNat 64 (count p s s)).toNat < 16) = false
      rw [toNatN, full]
      rfl
    obtain ⟨cap, ready⟩ := next.orderAt (j := (44 : SiteIndex)) entry .x20 .x17 _ _ true false 6 loadedCount
      (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl testCount rfl
    obtain ⟨adjust, out⟩ := ready.addAt (j := (45 : SiteIndex)) entry .x20 .zero 0 15 rfl rfl rfl
    refine ⟨_, ?_, ⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
    · simpa [capacityActiveTrace, full, observation, observe, siteAt, sites, List.append_assoc] using (((load.append gate).append limit).append cap).append adjust
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
    · simp [shiftTop, full, capacity, Discv5.Reference.CandidateFind.capacity, prepared, Gpr.write,
        writeAdvance, read_put_other, read_put]

  · have below : count p s s ≤ capacity - 1 := by omega
    have testCount : (if true then decide ((BitVec.ofNat 64 (count p s s)).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 (count p s s)).toNat)) = true := by
      change decide ((BitVec.ofNat 64 (count p s s)).toNat < 16) = true
      rw [toNatN]
      change count p s s ≤ 16 at bound
      change count p s s ≠ 16 at full
      exact decide_eq_true (by omega)
    obtain ⟨cap, out⟩ := next.orderAt (j := (45 : SiteIndex)) entry .x20 .x17 _ _ true true 6 loadedCount
      (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl testCount rfl
    refine ⟨_, ?_, ⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
    · simpa [capacityActiveTrace, full, observation, observe, siteAt, sites, List.append_assoc] using ((load.append gate).append limit).append cap
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
    · simpa [shiftTop, Nat.min_eq_left below, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg


def installCopyTrace (s : Machine) (base : Address) (i : Nat) : List Access :=
  [observation s base 55, observation s base 56, observation s base 57,
   observation s base 58, observation s base 59, observation s base 60,
   observation s base 61, observation s base 62] ++
   (Discv5.Copy.RISCV64.publicTrace (childPC base .copy) 104 (slot s i) (node s)).map copyAccess

theorem install_copy_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 55 i i t) (fit : i < capacity) :
    ∃ u, Replay base (link s) t (installCopyTrace s base i) u ∧ InstallRegisters p s base 63 i u ∧
      (∀ a, ¬(⟨slot s i,104⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  let index := BitVec.ofNat 64 i
  obtain ⟨a, ca⟩ := start.cursor.addAt (j := (56 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  obtain ⟨b, cb⟩ := ca.multiplyAt (j := (57 : SiteIndex)) entry .x21 .x19 .x17 index 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨c, cc⟩ := cb.sumAt (j := (58 : SiteIndex)) entry .x21 .x21 .x9
    (BitVec.ofNat 64 (i * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, index, scale_product i fit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨d, cd⟩ := cc.addAt (j := (59 : SiteIndex)) entry .x21 .x21
    (BitVec.ofNat 64 (i * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.moveAt (j := (60 : SiteIndex)) entry .x10 .x21 (slot s i)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]) rfl rfl
  obtain ⟨f, cf⟩ := ce.moveAt (j := (61 : SiteIndex)) entry .x11 .x18 (node s)
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.nodeReg) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (62 : SiteIndex)) entry .x12 .zero 0 104 rfl rfl rfl
  let t56 := writeAdvance base 55 t .x17 (0 + (112#12).signExtend 64) (sitePC base 56)
  let t57 := writeAdvance base 56 t56 .x21
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 index 112#64 lowProduct.result_part) (sitePC base 57)
  let t58 := writeAdvance base 57 t57 .x21 (BitVec.ofNat 64 (i * 112) + lookup s) (sitePC base 58)
  let t59 := writeAdvance base 58 t58 .x21 ((BitVec.ofNat 64 (i * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 59)
  let t60 := writeAdvance base 59 t59 .x10 (slot s i) (sitePC base 60)
  let t61 := writeAdvance base 60 t60 .x11 (node s) (sitePC base 61)
  let t62 := writeAdvance base 61 t61 .x12 (0 + (104#12).signExtend 64) (sitePC base 62)
  let before := enterChild base 172 .copy t62
  obtain ⟨edge, frame, pc, returnReg, _⟩ := enter_child entry cg.frame 62 .copy cg.pc (-10444)
    rfl rfl rfl (child_halfword entry .copy)
  have dst : before.regs.get? .x10 = some (slot s i) := by
    simp [before, t62, t61, t60, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have src : before.regs.get? .x11 = some (node s) := by
    simp [before, t62, t61, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have length : before.regs.get? .x12 = some (BitVec.ofNat 64 104) := by
    simp [before, t62, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have sp : before.regs.get? .x2 = some (callerStack s).base := by
    simpa [before, enterChild, read_put_other] using cg.stack
  have table (a : Address) (inside : (⟨slot s i,104⟩ : Region).Contains a) : (tableLoan s).Contains a := by
    apply slot_in_table entry fit
    change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 104 at inside
    change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
    omega
  have dstValid : (⟨slot s i,104⟩ : Region).Valid := by
    have field := slot_valid entry fit
    change (slot s i).toNat + 112 ≤ 2^64 at field
    change (slot s i).toNat + 104 ≤ 2^64
    omega
  have apart : (⟨node s,104⟩ : Region).Disjoint ⟨slot s i,104⟩ := by
    intro addr left right
    exact (entry.stableSeparate addr (.inr (.inr (table addr right)))).2.2 left
  obtain ⟨u, call, at63, copied⟩ :=
    run_copy_canonical entry checked frame (by decide +kernel : (172, Callee.copy) ∈ calls) pc dst src length returnReg sp
      (by decide) entry.nodeValid dstValid apart (fun _ own => .inr (.inr (.inl own))) table
  have path := ((((((a.append b).append c).append d).append e).append f).append g).append edge
  have after : Cursor p s base 63 u := ⟨copied.frame, at63, copied.stack.trans sp⟩
  refine ⟨_, ?_, ⟨after, copied.keepSpills entry table (start.spills.same rfl), ?_, ?_⟩, copied.outside⟩
  · simpa [installCopyTrace, path, observation, observe, siteAt, sites, List.append_assoc] using path.append call
  · rw [copied.registers .x9 rfl]
    simpa [before, t62, t61, t60, t59, t58, t57, t56, enterChild, prepared, Gpr.write, writeAdvance,
      read_put_other] using start.lookupReg
  · rw [copied.registers .x21 rfl]
    simp [before, t62, t61, t60, t59, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]


open Discv5.Bucket.RISCV64 (patchWord)

def clearSlotEvent (s : Machine) (base : Address) (i : Nat) : Access :=
  ⟨sitePC base 63, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 63) (siteAt 63).encoding,
    none, some (slot s i + 104#64, 8)⟩

theorem clear_slot_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 63 i t) (fit : i < capacity) :
    ∃ u, Replay base (link s) t [clearSlotEvent s base i] u ∧ InstallRegisters p s base 64 i u ∧
      (∀ a, ¬(⟨slot s i + 104#64,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  have width : ∀ j < 8, Writable s (slot s i + 104#64 + BitVec.ofNat 64 j) :=
    fun j yes => .inr (.inr (slot_span entry fit (off := 104) (n := 8) (by decide) j yes))
  have span : Span ⟨slot s i + 104#64,8⟩ (slot s i + 104#64) 8 := by
    intro j fits
    apply offset_in_region _ fits
    have valid := slot_valid entry fit
    change (slot s i).toNat + 112 ≤ 2^64 at valid
    change (slot s i + 104#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨run, cursor⟩ := ready.cursor.storeAt (j := (64 : SiteIndex)) entry .zero .x21 (slot s i) 0 104
    (by simpa [prepared, Gpr.read, read_put_other] using ready.slotReg) rfl width (slot_state_aligned entry fit) rfl rfl
  let storage := patchWord (prepared base 63 t) (p.physical (slot s i + 104#64)) 0
  let u := put storage .PC (sitePC base 64)
  have memoryFrame (a : Address) (outside : ¬(⟨slot s i+104#64,8⟩ : Region).Contains a)
      (legal : Readable p s a ∨ Writable s a) :
      u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? :=
    patch_outside_loan entry span width (slot_state_aligned entry fit) outside legal
  have spills : SpillIntact p s u := by
    intro a inside
    have outside : ¬(⟨slot s i+104#64,8⟩ : Region).Contains a := by
      intro stored
      exact entry.stackSeparate a (.inl inside) (table_within_lookup entry (slot_in_table entry fit (by
        have h := slot_valid entry fit
        change (slot s i).toNat + 112 ≤ 2^64 at h
        change (slot s i + 104#64).toNat ≤ a.toNat ∧ a.toNat < (slot s i + 104#64).toNat + 8 at stored
        rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt (by omega)] at stored
        change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
        omega)))
    exact (memoryFrame a outside (.inr (.inl inside))).trans (ready.spills a inside)
  have event : observation t base 63 = clearSlotEvent s base i := by
    change Access.mk _ _ none (some ((t.regs.get? .x21).getD 0 + (104#12).signExtend 64, 8)) = _
    simp [clearSlotEvent, ready.slotReg]
  refine ⟨u, by simpa only [event] using run, ⟨cursor, spills, ?_, ?_⟩, memoryFrame⟩
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.lookupReg
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.slotReg


def countReadEvent (s : Machine) (base : Address) : Access :=
  ⟨sitePC base 64, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 64) (siteAt 64).encoding,
    some (countAddress s, 8), none⟩

def cappedCountTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  [countReadEvent s base, observation s base 65, observation s base 66, observation s base 67] ++
    if count p s s + 1 ≤ capacity then [] else [observation s base 68]

theorem capped_count_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ u, Replay base (link s) t (cappedCountTrace p s base) u ∧ InstallRegisters p s base 69 i u ∧
      u.regs.get? .x5 = some (BitVec.ofNat 64 (incrementedCount p s)) ∧ u.mem = t.mem := by
  have width : ∀ j < 8, Readable p s (countAddress s + BitVec.ofNat 64 j) :=
    fun j fits => .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry j fits)))))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨read, r⟩ := ready.cursor.loadAt (j := (65 : SiteIndex)) entry .x9 .x5 (lookup s) 48
    (by simpa [prepared, Gpr.read, read_put_other] using ready.lookupReg) width aligned rfl rfl
  obtain ⟨inc, c⟩ := r.addAt (j := (66 : SiteIndex)) entry .x5 .x5 (BitVec.ofNat 64 (count p s s)) 1
    (by
      simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
      exact previous) rfl rfl
  obtain ⟨limit, l⟩ := c.addAt (j := (67 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let t65 := writeAdvance base 64 t .x5 (mappedBytes (view p t) (countAddress s) 8) (sitePC base 65)
  let t66 := writeAdvance base 65 t65 .x5 (BitVec.ofNat 64 (count p s s) + (1#12).signExtend 64) (sitePC base 66)
  let t67 := writeAdvance base 66 t66 .x17 (0 + (16#12).signExtend 64) (sitePC base 67)
  let added := BitVec.ofNat 64 (count p s s + 1)
  have sum : BitVec.ofNat 64 (count p s s) + (1#12).signExtend 64 = added := by
    exact (BitVec.ofNat_add ..).symm
  have amount : Gpr.x5.read (prepared base 67 t67) = some added := by
    simp [t67, t66, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
    exact sum
  have itsLimit : Gpr.x17.read (prepared base 67 t67) = some 16 := by
    simp [t67, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have bound := entry.countLimit
  have toNat : added.toNat = count p s s + 1 := by
    unfold added
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change count p s s ≤ 16 at bound
    omega
  have event : observation t base 64 = countReadEvent s base := by
    change Access.mk _ _ (some ((t.regs.get? .x9).getD 0 + (48#12).signExtend 64, 8)) none = _
    simp [countReadEvent, countAddress, ready.lookupReg]
  have ev65 (m : Machine) : observation m base 65 = observation s base 65 := rfl
  have ev66 (m : Machine) : observation m base 66 = observation s base 66 := rfl
  have ev67 (m : Machine) : observation m base 67 = observation s base 67 := rfl
  have ev68 (m : Machine) : observation m base 68 = observation s base 68 := rfl
  by_cases allowed : count p s s + 1 ≤ capacity
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = true := by
      change decide (added.toNat ≤ 16) = true
      rw [toNat]
      exact decide_eq_true allowed
    obtain ⟨run, out⟩ := l.orderAt (j := (69 : SiteIndex)) entry .x17 .x5 16 added false true 6 itsLimit amount rfl test rfl
    refine ⟨_, ?_, ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl⟩
    · simpa only [cappedCountTrace, if_pos allowed, event, ev65, ev66, ev67, ev68, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using (((read.append inc).append limit).append run)
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · simp [incrementedCount, Nat.min_eq_left allowed, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other,
        read_put, BitVec.ofNat_add]

  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = false := by
      change decide (added.toNat ≤ 16) = false
      rw [toNat]
      exact decide_eq_false allowed
    obtain ⟨run, capped⟩ := l.orderAt (j := (68 : SiteIndex)) entry .x17 .x5 16 added false false 6 itsLimit amount rfl test rfl
    obtain ⟨move, out⟩ := capped.addAt (j := (69 : SiteIndex)) entry .x5 .zero 0 16 rfl rfl rfl
    refine ⟨_, ?_, ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl⟩
    · simpa only [cappedCountTrace, if_neg allowed, event, ev65, ev66, ev67, ev68, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using (((read.append inc).append limit).append run).append move
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · unfold incrementedCount
      rw [Nat.min_eq_right (Nat.le_of_not_ge allowed)]
      simp [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put]
      rfl



def countWriteEvent (s : Machine) (base : Address) : Access :=
  ⟨sitePC base 69, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 69) (siteAt 69).encoding,
    none, some (countAddress s, 8)⟩

theorem commit_count_public {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ restore final, restore.regs.get? .x2 = some (callerStack s).base ∧
      Replay base (link s) t (cappedCountTrace p s base ++ [countWriteEvent s base, observation s base 70,
        observation s base 71] ++ restoresTrace s restore base 13 (by decide) ++
        [observation s base 86, observation s base 87]) final ∧ final.regs.get? .PC = some (link s) := by
  obtain ⟨before, cap, c, value, memory⟩ := capped_count_public entry ready previous
  have width : ∀ j < 8, Writable s (countAddress s + BitVec.ofNat 64 j) :=
    fun j fit => .inr (.inr (count_span entry j fit))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨write, w⟩ := c.cursor.storeAt (j := (70 : SiteIndex)) entry .x5 .x9 (lookup s)
    (BitVec.ofNat 64 (incrementedCount p s)) 48
    (by simpa [prepared, Gpr.read, read_put_other] using c.lookupReg)
    (by simpa [prepared, Gpr.read, read_put_other] using value) width aligned rfl rfl
  let written := patchWord (prepared base 69 before) (p.physical (countAddress s)) (BitVec.ofNat 64 (incrementedCount p s))
  let at70 := put written .PC (sitePC base 70)
  have span : Span ⟨countAddress s,8⟩ (countAddress s) 8 := by
    intro j fit
    apply offset_in_region _ fit
    have valid := table_valid entry
    change (countAddress s).toNat + 1800 ≤ 2^64 at valid
    change (countAddress s).toNat + 8 ≤ 2^64
    omega
  have memoryFrame (a : Address) (outside : ¬(⟨countAddress s,8⟩ : Region).Contains a)
      (legal : Readable p s a ∨ Writable s a) :
      at70.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? := by
    have patch := patch_outside_loan (t := prepared base 69 before) (value := BitVec.ofNat 64 (incrementedCount p s))
      entry span width aligned outside legal
    exact patch.trans (congrArg (fun m => m[(p.physical a).toNat]?) memory)
  have intact : SpillIntact p s at70 := by
    intro a sp
    have outside : ¬(⟨countAddress s,8⟩ : Region).Contains a := by
      intro overlap
      apply entry.stackSeparate a (.inl sp)
      apply table_within_lookup entry
      change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 8 at overlap
      change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 1800
      omega
    exact (memoryFrame a outside (.inr (.inl sp))).trans (ready.spills a sp)
  obtain ⟨success, next⟩ := w.addAt (j := (71 : SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
  obtain ⟨jump, exit⟩ := next.jumpAt (j := (73 : SiteIndex)) entry 4 rfl rfl
  let beforeExit := jumpTo (writeAdvance base 70 at70 .x10 (0 + (1#12).signExtend 64) (sitePC base 71)) (sitePC base 73)
  obtain ⟨final, rest, pc⟩ := restore_complete_witness entry exit.frame exit.pc exit.stack
    (intact.same (rfl : beforeExit.mem = at70.mem))
  have event : observation before base 69 = countWriteEvent s base := by
    change Access.mk _ _ none (some ((before.regs.get? .x9).getD 0 + (48#12).signExtend 64, 8)) = _
    simp [countWriteEvent, countAddress, c.lookupReg]
  have ev70 (m : Machine) : observation m base 70 = observation s base 70 := rfl
  have ev71 (m : Machine) : observation m base 71 = observation s base 71 := rfl
  refine ⟨beforeExit, final, exit.stack, ?_, pc⟩
  simpa only [event, ev70, ev71, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
    (((cap.append write).append success).append jump).append rest

theorem success_public_witness {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i (shiftTop p s) t)
    (table : KnownTable p s t) (within : i ≤ count p s s) (fit : i < capacity) :
    ∃ restore final, restore.regs.get? .x2 = some (callerStack s).base ∧
      Replay base (link s) t
        (((shiftLoopTrace s base (shiftTop p s) (shiftTop p s - i) ++ installCopyTrace s base i) ++
          [clearSlotEvent s base i]) ++ (cappedCountTrace p s base ++ [countWriteEvent s base,
          observation s base 70, observation s base 71] ++ restoresTrace s restore base 13 (by decide) ++
          [observation s base 86, observation s base 87])) final ∧ final.regs.get? .PC = some (link s) := by
  have top : i ≤ shiftTop p s := Nat.le_min.mpr ⟨within, by
    change i < 16 at fit
    change i ≤ 15
    omega⟩
  obtain ⟨u, shifted, atInstall, shift⟩ := shift_loop_public entry checked start top (shift_top_lt p s)
  obtain ⟨v, installed, atClear, copyFrame⟩ := install_copy_public entry checked atInstall fit
  obtain ⟨w, cleared, atCommit, clearFrame⟩ := clear_slot_public entry atClear fit
  have data : mappedBytes (view p w) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) := by
    rw [← count_word entry table]
    apply mappedBytes_congr_at
    intro j fits
    let a := countAddress s + BitVec.ofNat 64 j
    have here : (⟨countAddress s,8⟩ : Region).Contains a := by
      apply offset_in_region _ fits
      have valid := table_valid entry
      change (countAddress s).toNat + 1800 ≤ 2^64 at valid
      change (countAddress s).toNat + 8 ≤ 2^64
      omega
    have grant : Readable p s a := .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry j fits)))))
    have memory := (clearFrame a (fun hit => table_count_separate entry fit a here (state_region_in_slot entry fit hit)) (.inl grant)).trans
      ((copyFrame a (fun hit => table_count_separate entry fit a here (record_region_in_slot hit)) (.inl grant)).trans
        (shift a (fun k _ upper hit =>
          table_count_separate entry (Nat.lt_of_le_of_lt upper (shift_top_lt p s)) a here hit) (.inl grant)))
    exact congrArg (fun val : Option (BitVec 8) => val.getD 0) memory
  obtain ⟨restore, final, stack, committed, pc⟩ := commit_count_public entry atCommit data
  exact ⟨restore, final, stack, (((shifted.append installed).append cleared).append committed), pc⟩

theorem completed_public_trace_success {p q : Placement} {s t final other : Machine}
    {base : Address} {trace otherTrace : List Access}
    (first : Entry p s base) (second : Entry q t base) (pub : SamePublic p q s t)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false)
    (allowed : remainingPosition p s 0 (count p s s) < capacity)
    (left : Completed base s final trace) (right : Completed base t other otherTrace) :
    trace = otherTrace := by
  have distinctB : identifier (view q t) (localId q t) ≠ identifier (view q t) (node t) := by
    rw [← pub.localId, ← pub.incomingId]
    exact distinct
  have freshB : alreadyKnown (readNode (view q t) (node t)) (active q t t) = false := by
    have sameKnown : alreadyKnown (readNode (view p s) (node s)) (active p s s) =
        alreadyKnown (readNode (view q t) (node t)) (active q t t) := by
      rw [known_by_ids, known_by_ids, candidate_ids_public pub]
      simp only [readNode]
      rw [pub.incomingId]
    exact sameKnown.symm.trans fresh
  obtain ⟨eqA, eqFinalA, beforeA, outA, a, x, eqEntryA, eqCallA, eqPcA, eqLinkA, eqLeftA, eqRightA, eqCountA,
    entryA, callA, frameA, memA, argA, nodeA, spA, linkA, cursorA, spilledA, x9A, x18A, tableA, resultA, runA⟩ := first_find_witness first distinct
  obtain ⟨eqB, eqFinalB, beforeB, outB, b, y, eqEntryB, eqCallB, eqPcB, eqLinkB, eqLeftB, eqRightB, eqCountB,
    entryB, callB, frameB, memB, argB, nodeB, spB, linkB, cursorB, spilledB, x9B, x18B, tableB, resultB, runB⟩ := first_find_witness second distinctB
  have equalPublic : Discv5.Requirements.ByteEqual.RISCV64.PublicEq eqA eqB := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.PublicEq,
      Discv5.Model.ByteEqual.RISCV64.pc, Discv5.Model.ByteEqual.RISCV64.left,
      Discv5.Model.ByteEqual.RISCV64.right, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.remaining, Discv5.Model.ByteEqual.RISCV64.link,
      eqPcA, eqPcB, eqLinkA, eqLinkB, eqLeftA, eqLeftB, eqRightA, eqRightB,
      eqCountA, eqCountB, pub.localAddress, pub.nodeAddress]
  have equalEvents := checked_callees.compare.publicTrace (view p eqA) (view q eqB) eqA eqB eqFinalA eqFinalB a b
    eqEntryA eqEntryB equalPublic eqCallA eqCallB
  have findPublic := find_public_inputs first second pub frameA frameB memA memB argA argB nodeA nodeB spA spB linkA linkB
  have findEvents := checked_callees.find.publicTrace p q beforeA beforeB (childPC base .find) outA outB x y
    entryA entryB findPublic callA callB
  obtain ⟨scanA, setupA, scanCursorA⟩ := scan_start_public_witness first cursorA spilledA x9A x18A tableA memA argA nodeA resultA fresh
  obtain ⟨scanB, setupB, scanCursorB⟩ := scan_start_public_witness second cursorB spilledB x9B x18B tableB memB argB nodeB resultB freshB
  have setupEq : scanStartTrace s base = scanStartTrace t base := by
    have ev26 : observation s base 26 = observation t base 26 := rfl
    have ev28 : observation s base 28 = observation t base 28 := rfl
    simp only [scanStartTrace, ev26, ev28, countAddress, pub.lookupAddress]
  rw [← setupEq] at setupB
  obtain ⟨scanTrace, orderedA, orderedB, orderA, orderB, nextA, nextB⟩ :=
    public_scan_order first second pub checked_callees 0 (count p s s) scanA scanB scanCursorA scanCursorB (by omega)
  have within : remainingPosition p s 0 (count p s s) ≤ count p s s := by
    rw [position_model, ← active_length p s s]
    exact position_bound _ _ _
  have topEq : shiftTop p s = shiftTop q t := by simp [shiftTop, pub.countEq]
  obtain ⟨gateA, gateRunA, shiftsA, knownA⟩ := capacity_active_public first nextA within allowed
  obtain ⟨gateB, gateRunB, shiftsB, knownB⟩ := capacity_active_public second nextB (by rw [← pub.countEq]; exact within) allowed
  have capEq : capacityActiveTrace p s base = capacityActiveTrace q t base := by
    have e40 : observation s base 40 = observation t base 40 := rfl
    have e41 : observation s base 41 = observation t base 41 := rfl
    have e42 : observation s base 42 = observation t base 42 := rfl
    have e43 : observation s base 43 = observation t base 43 := rfl
    have e44 : observation s base 44 = observation t base 44 := rfl
    simp only [capacityActiveTrace, pub.countEq, e40, e41, e42, e43, e44]
  rw [← capEq] at gateRunB
  obtain ⟨restoreA, endA, stackA, tailA, doneA⟩ := success_public_witness first checked_callees shiftsA knownA within allowed
  obtain ⟨restoreB, endB, stackB, tailB, doneB⟩ := success_public_witness second checked_callees shiftsB knownB (by rw [← pub.countEq]; exact within) allowed
  have slotEq (k : Nat) : slot s k = slot t k := by simp [slot, pub.lookupAddress]
  have installEq (k : Nat) : installCopyTrace s base k = installCopyTrace t base k := by
    simp only [installCopyTrace, slotEq, pub.nodeAddress]
    rfl
  have clearEq (k : Nat) : clearSlotEvent s base k = clearSlotEvent t base k := by
    simp only [clearSlotEvent, slotEq]
  have cappedEq : cappedCountTrace p s base = cappedCountTrace q t base := by
    have e65 : observation s base 65 = observation t base 65 := rfl
    have e66 : observation s base 66 = observation t base 66 := rfl
    have e67 : observation s base 67 = observation t base 67 := rfl
    have e68 : observation s base 68 = observation t base 68 := rfl
    simp only [cappedCountTrace, countReadEvent, countAddress, pub.lookupAddress, pub.countEq, e65, e66, e67, e68]
  have writeEq : countWriteEvent s base = countWriteEvent t base := by
    simp [countWriteEvent, countAddress, pub.lookupAddress]
  obtain ⟨shapeA, _⟩ := replay_trace_unique first left.1 left.2 ((((runA.append setupA).append orderA).append gateRunA).append tailA) doneA
  obtain ⟨shapeB, _⟩ := replay_trace_unique second right.1 right.2 ((((runB.append setupB).append orderB).append gateRunB).append tailB) doneB
  rw [shapeA, shapeB, spills_trace_public pub, setup_trace_public pub,
    setup_register_event_public s t base 21 (by decide),
    setup_register_event_public s t base 22 (by decide),
    setup_register_event_public s t base 23 (by decide),
    setup_register_event_public s t base 24 (by decide),
    setup_register_event_public s t base 25 (by decide), equalEvents, findEvents,
    topEq, shift_trace_public pub, installEq, clearEq, cappedEq, writeEq,
    restores_trace_public pub stackA stackB]
  rfl

end Discv5.CandidateInsert.RISCV64
