import Proofs.Discv5CandidateInsertRISCV64TraceCode

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement push_sp)

def DataGranted (p : Placement) (s : Machine) (e : Access) : Prop :=
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    Readable p s (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    Writable s (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i))

theorem spill_data_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n < 13) :
    DataGranted p s (observation (pushState p s base n) base ⟨n + 1, by omega⟩) := by
  let index : SiteIndex := ⟨n + 1, by omega⟩
  obtain ⟨_, _, opcode⟩ := spill_opcode n fit index rfl
  have stack : (pushState p s base n).regs.get? .x2 = some (callerStack s).base := push_sp p s base n
  have sign : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  change DataGranted p s (observation (pushState p s base n) base index)
  unfold DataGranted observation observe
  rw [opcode]
  simp only
  constructor
  · intro a w impossible
    contradiction
  · intro a w hit i fits
    simp only [baseRegister, stack, Option.getD_some, sign, Option.some.injEq, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩
    have span := (spill_slot entry n fit).1 i fits
    have own : Writable s ((callerStack s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i) := .inl span
    exact ⟨own, (entry.platform.writeGrant _ own).1⟩


theorem spills_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay base (link s) s trace (pushState p s base n) ∧
      trace.length = n + 1 ∧ ∀ e ∈ trace, DataGranted p s e := by
  induction n with
  | zero =>
    refine ⟨_, allocate_stack entry, rfl, ?_⟩
    intro e inside
    simp only [List.mem_singleton] at inside
    subst e
    simp [DataGranted, observation, observe, siteAt, sites]
  | succ n ih =>
    obtain ⟨trace, run, size, granted⟩ := ih (by omega)
    refine ⟨_, run.append (spill_one entry n (by omega)), ?_, ?_⟩
    · simp [List.length_append, size]
    · intro e inside
      rcases List.mem_append.mp inside with earlier | later
      · exact granted e earlier
      · simp only [List.mem_singleton] at later
        subst e
        exact spill_data_granted entry n (by omega)


open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (view word_regs savedGpr)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem pushed_input_trace (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    simp only [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState, Discv5.Bucket.RISCV64.pushState, read_put_other _ _ _ _ pc,
      word_regs, read_put_other _ _ _ _ next]
    exact ih


private theorem plain_data_granted (p : Placement) (s t : Machine) (base : Address) (site : SiteIndex)
    (read : (observation t base site).read = none) (write : (observation t base site).write = none) :
    DataGranted p s (observation t base site) := by
  constructor
  · intro a n h
    rw [read] at h
    contradiction
  · intro a n h
    rw [write] at h
    contradiction

theorem compare_setup_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 21 t ∧
      t.regs.get? .x9 = some (lookup s) ∧ t.regs.get? .x18 = some (node s) ∧
      t.regs.get? .x10 = some (localId p s) ∧ t.regs.get? .x11 = some (node s) ∧
      t.regs.get? .x12 = some 32 ∧ t.mem = (spillMemory p s 13).mem ∧
      (∀ i < 13, ∃ value, savedGpr t i = some value) ∧ trace.length = 21 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨trace, start, traceLength, traceGranted⟩ := spills_granted entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide), Discv5.Bucket.RISCV64.push_pc p s base 13, Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (scratch s) :=
    (pushed_input_trace p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.contextReg
  have reg11 : u.regs.get? .x11 = some (lookup s) :=
    (pushed_input_trace p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.lookupReg
  have reg12 : u.regs.get? .x12 = some (node s) :=
    (pushed_input_trace p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.nodeReg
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
  refine ⟨_, _, ((((((start.append a).append b).append d).append e).append f).append g).append h, ch,
    ?_, ?_, ?_, ?_, ?_, Discv5.Bucket.RISCV64.push_mem p s base 13, ?_, ?_, ?_⟩
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [localId, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · intro i fit
    obtain ⟨value, saved⟩ := entry.saved i fit
    have previous := (Discv5.Bucket.RISCV64.saved_values_equal p s base 13 i).trans saved
    match i with
    | 2 | 3 | 11 =>
      simp [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
    | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 =>
      exact ⟨value, by simpa [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put] using previous⟩
    | _ + 13 => omega

  · simp [List.length_append, traceLength]

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (((((((spilled | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact traceGranted event spilled
    · exact plain_data_granted p s _ base 14 rfl rfl
    · exact plain_data_granted p s _ base 15 rfl rfl
    · exact plain_data_granted p s _ base 16 rfl rfl
    · change DataGranted p s (observation at17 base 17)
      have read : (observation at17 base 17).read = some (context s, 8) := by
        change some ((at17.regs.get? .x26).getD 0 + (8#12).signExtend 64, 8) = _
        simp [at17, at16, at15, prepared, writeAdvance, Gpr.write, read_put_other, read_put, context]
      have write : (observation at17 base 17).write = none := rfl
      constructor
      · intro a n h i fit
        rw [read] at h
        have eq := Option.some.inj h
        cases eq
        exact ⟨.inl (byte i fit), (entry.platform.readGrant _ (.inl (byte i fit))).1⟩
      · intro a n h
        rw [write] at h
        contradiction
    · exact plain_data_granted p s _ base 18 rfl rfl
    · exact plain_data_granted p s _ base 19 rfl rfl
    · exact plain_data_granted p s _ base 20 rfl rfl


theorem equal_data_granted {p : Placement} {s before after : Machine} {base : Address} {trace : List Access}
    (checked : Checked) (entry : Discv5.Requirements.ByteEqual.RISCV64.Entry (view p before) before)
    (lift : ∀ a, Discv5.Requirements.ByteEqual.RISCV64.DataAuthorized before a → Readable p s a)
    (run : ChildRun base .equal before trace after) : ∀ e ∈ trace, DataGranted p s e := by
  cases run with
  | equal completed =>
    intro event included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have grants := (checked.compare.memorySafety (view p before) before entry).2 after _ completed
    constructor
    · intro addr n read i fit
      change source.data.map byteRead = some (addr, n) at read
      cases data : source.data with
      | none => simp [data] at read
      | some value =>
        simp only [data, Option.map_some, byteRead, Option.some.injEq, Prod.mk.injEq] at read
        rcases read with ⟨rfl, rfl⟩
        have zero : i = 0 := by omega
        subst i
        simp only [show BitVec.ofNat 64 0 = 0 from rfl, BitVec.add_zero]
        have member : value ∈ (List.filterMap Discv5.Model.ByteEqual.RISCV64.Observation.data _) :=
          List.mem_filterMap.mpr ⟨source, sourceIn, data⟩
        have granted := grants.2.1 value member
        simpa using (show Readable p s value ∧ p.readable value from ⟨lift value granted.1, granted.2⟩)
    · intro addr n write
      change (none : Option (Address × Nat)) = some (addr, n) at write
      contradiction


private theorem linked_equal_result_trace {p : Placement} {s u : Machine} {base : Address}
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


theorem compare_call_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 22 t ∧
      t.regs.get? .x9 = some (lookup s) ∧ t.regs.get? .x18 = some (node s) ∧
      t.regs.get? .x10 = some (if identifier (view p s) (localId p s) =
        identifier (view p s) (node s) then 1 else 0) ∧
      t.mem = (spillMemory p s 13).mem ∧ (∀ i < 13, ∃ value, savedGpr t i = some value) ∧ trace.length ≤ 314 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨prefixTrace, v, preamble, cursor, retainedLookup, retainedNode, a, b, n, mem, savedRegs, prefixLength, prefixGranted⟩ := compare_setup_granted entry
  let u := enterChild base 48 .equal v
  have marker : (48, Callee.equal) ∈ calls := by decide +kernel
  obtain ⟨edge, f, pc, returnArg, edgeMem⟩ :=
    enter_child entry cursor.frame 21 .equal cursor.pc (-10272) rfl rfl rfl (child_halfword entry .equal)
  have untouched (r : Register) (npc : r ≠ .nextPC) (ra : r ≠ .x1) (pc : r ≠ .PC) :
      u.regs.get? r = v.regs.get? r := by
    exact (read_put_other _ _ _ _ pc).trans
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
  obtain ⟨t, trace, run, done⟩ := child_terminates (base := base) checked .equal p child
  have childBound : trace.length ≤ 292 := by
    cases run with
    | equal call =>
      have limit := (checked.compare.termination (view p u) u child).2 t _ call.1
      simpa [Discv5.Requirements.ByteEqual.RISCV64.retirementBudget,
        Discv5.Requirements.ByteEqual.RISCV64.count, Discv5.Model.ByteEqual.RISCV64.remaining,
        argMap.2.2] using limit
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
  have step : Replay base (link s) u trace t := by
    have joined := Replay.child .equal 48 marker pc nonstop returnArg run done (.done t)
    simpa only [List.append_nil] using joined
  obtain ⟨ret, same⟩ := compare_returns checked child run
  refine ⟨_, t, (preamble.append edge).append step, ⟨frame_equal f same, done, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (same.registers .x2 rfl).trans sp
  · exact (same.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans retainedLookup)
  · exact (same.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans retainedNode)
  · rw [linked_equal_result_trace entry f argMap.1 argMap.2.1 argMap.2.2] at ret
    exact ret
  · exact same.memory.trans (edgeMem.trans mem)
  · intro i fit
    obtain ⟨value, val⟩ := savedRegs i fit
    match i with
    | 0 => exact ⟨resumePC base 48, (same.registers .x1 rfl).trans returnArg⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact ⟨value, (same.registers _ rfl).trans ((untouched _ (by decide) (by decide) (by decide)).trans val)⟩
    | _ + 13 => omega

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (earlier | rfl) | childEvent
    · exact prefixGranted event earlier
    · exact plain_data_granted p s _ base 21 rfl rfl
    · apply equal_data_granted checked child ?_ run event childEvent
      intro address authorized
      change Discv5.Requirements.ByteEqual.RISCV64.DataAuthorized u address at authorized
      simp only [Discv5.Requirements.ByteEqual.RISCV64.DataAuthorized,
        Discv5.Requirements.ByteEqual.RISCV64.leftExtent, Discv5.Requirements.ByteEqual.RISCV64.rightExtent,
        Discv5.Requirements.ByteEqual.RISCV64.count, Discv5.Model.ByteEqual.RISCV64.left,
        Discv5.Model.ByteEqual.RISCV64.right, Discv5.Model.ByteEqual.RISCV64.remaining,
        argMap.1, argMap.2.1, argMap.2.2, Option.getD_some] at authorized
      rcases authorized with hereLocal | node
      · exact .inr (.inl hereLocal)
      · exact .inr (.inr (.inl (node_id_contains node)))


theorem restore_data_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (stack : start.regs.get? .x2 = some (callerStack s).base)
    (n : Nat) (fit : n < 13) :
    DataGranted p s (observation (restored s start base n) base ⟨73+n, by omega⟩) := by
  let index : SiteIndex := ⟨73+n, by omega⟩
  obtain ⟨_, _, opcode⟩ := restore_opcode n fit index rfl
  have known : (restored s start base n).regs.get? .x2 = some (callerStack s).base :=
    (restored_keep s start base n .x2 (.inl rfl)).trans stack
  have sign : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega
  change DataGranted p s (observation (restored s start base n) base index)
  unfold DataGranted observation observe
  rw [opcode]
  simp only
  constructor
  · intro a w hit i fits
    simp only [baseRegister, known, Option.getD_some, sign, Option.some.injEq, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩
    have span := (spill_slot entry n fit).1 i fits
    have own : Readable p s ((callerStack s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i) := .inr (.inr (.inr (.inr (.inl span))))
    exact ⟨own, (entry.platform.readGrant _ own).1⟩
  · intro a w impossible
    contradiction

theorem restores_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start) (pc : start.regs.get? .PC = some (restorePC base 0))
    (stack : start.regs.get? .x2 = some (callerStack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fit : n ≤ 13) :
    ∃ trace, Replay base (link s) start trace (restored s start base n) ∧ trace.length = n ∧
      ∀ e ∈ trace, DataGranted p s e := by
  induction n with
  | zero => exact ⟨[], .done _, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨trace, first, length, grant⟩ := ih (by omega)
    refine ⟨_, first.append (restore_one entry frame pc stack spilled n (by omega)), ?_, ?_⟩
    · simp [List.length_append, length]
    · intro e included
      rcases List.mem_append.mp included with earlier | last
      · exact grant e earlier
      · simp only [List.mem_singleton] at last
        subst e
        exact restore_data_granted entry stack n (by omega)


open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.Bucket.RISCV64 (saved_put add_immediate advance advanceData put_replace)

private theorem deallocate_trace {p : Placement} {initial s : Machine} {base : Address}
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

private theorem return_link_trace {p : Placement} {initial s : Machine} {base : Address}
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


theorem exit_candidate_insert_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (base + 204#64)) (sp : s.regs.get? .x2 = some (callerStack initial).base)
    (mem : SpillIntact p initial s) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem ∧ trace.length = 15 ∧ (∀ e ∈ trace, DataGranted p initial e) := by
  let spill := restored initial s base 13
  let popped := advanceData spill (base + 232#64) .x2 (stackPointer initial)
  let final := advance popped (link initial)
  obtain ⟨trace, native, traceLength, traceGranted⟩ := restores_granted entry frame pc sp mem 13 (by decide)
  have frameRestored : Frame p initial spill := restored_frame frame 13
  have stackRestored : spill.regs.get? .x2 = some (callerStack initial).base :=
    (restored_keep initial s base 13 .x2 (.inl rfl)).trans sp
  have release := deallocate_trace entry frameRestored (restored_pc pc 13) stackRestored
  have framePopped : Frame p initial popped := advance_data_frame frameRestored _ .x2 _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr initial i := by
    unfold popped advanceData
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_saved entry 13 i (by decide) fit
  have ra : popped.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans entry.linkReg
  have last := return_link_trace entry framePopped (read_put _ _ _) ra
  refine ⟨(trace ++ [observation spill base 86]) ++ [observation popped base 87], final, ?_, advance_frame framePopped _, read_put _ _ _, ?_, ?_, ?_, restored_mem initial s base 13, ?_, ?_⟩
  · exact (native.append release).append last
  · unfold final popped advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact restored_keep initial s base 13 .x10 (.inr rfl)
  · unfold final popped advance advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put, entry.stackReg]
  · intro i fit
    unfold final advance
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved i fit

  · simp [List.length_append, traceLength]

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (earlier | rfl) | rfl
    · exact traceGranted event earlier
    · exact plain_data_granted p initial _ base 86 rfl rfl
    · exact plain_data_granted p initial _ base 87 rfl rfl


theorem rejected_exit_granted {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (cursor : Cursor p s base 72 t) (spills : SpillIntact p s t) :
    ∃ trace u, Replay base (link s) t trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧ u.mem = t.mem ∧ trace.length = 16 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  let z := writeAdvance base 72 t .x10 (0#64 + (0#12).signExtend 64) (sitePC base 73)
  obtain ⟨zero, state⟩ :=
    cursor.addAt (j := (73 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  have argument : z.regs.get? .x10 = some 0 := by
    unfold z writeAdvance Gpr.write
    rw [read_put_other _ _ _ _ (by decide), read_put]
    rfl
  obtain ⟨trace, u, run, frame, pc, returnValue, sp, saved, mem, traceLength, tailGranted⟩ :=
    exit_candidate_insert_granted entry state.frame state.pc state.stack (spills.same (rfl : z.mem = t.mem))
  refine ⟨_, u, zero.append run, frame, pc, returnValue.trans argument, sp, saved, mem, ?_, ?_⟩

  · simp [List.length_append, traceLength]
  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with rfl | tail
    · exact plain_data_granted p s _ base 72 rfl rfl
    · exact tailGranted event tail


theorem reject_local_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (self : identifier (view p s) (localId p s) = identifier (view p s) (node s)) :
    ∃ trace u, Replay base (link s) s trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧
      u.mem = (spillMemory p s 13).mem ∧ trace.length ≤ 331 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨first, t, run, cursor, _, _, ret, mem, _, prefixBound, prefixGranted⟩ := compare_call_granted entry checked
  rw [if_pos self] at ret
  have known : Gpr.x10.read (prepared base 22 t) = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  obtain ⟨branchRun, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 1 false true 150 known rfl rfl rfl
  have intact : SpillIntact p s (jumpTo t (sitePC base 72)) := by
    intro a _
    exact congrArg (fun memory => memory[(p.physical a).toNat]?) mem
  obtain ⟨last, u, exit, frame, pc, result, sp, saved, unmoved, exitLength, exitGranted⟩ := rejected_exit_granted entry branchDone intact
  refine ⟨_, u, (run.append branchRun).append exit, frame, pc, result, sp, saved, unmoved.trans mem, ?_, ?_⟩

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, exitLength]
    omega
  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (earlier | rfl) | tail
    · exact prefixGranted event earlier
    · exact plain_data_granted p s _ base 22 rfl rfl
    · exact exitGranted event tail


theorem find_data_granted {p : Placement} {s before after : Machine} {base : Address} {trace : List Access}
    (checked : Checked) (entry : Discv5.CandidateFind.RISCV64.Entry p before (childPC base .find))
    (stackRead : ∀ a, (Discv5.CandidateFind.RISCV64.stack before).Contains a → Readable p s a)
    (stackWrite : ∀ a, (Discv5.CandidateFind.RISCV64.stack before).Contains a → Writable s a)
    (tableRead : ∀ a, (Discv5.CandidateFind.RISCV64.tableLoan before).Contains a → Readable p s a)
    (inputRead : ∀ a, Discv5.CandidateFind.RISCV64.InputData before a → Readable p s a)
    (run : ChildRun base .find before trace after) : ∀ e ∈ trace, DataGranted p s e := by
  cases run with
  | find completed =>
    intro event included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have grant := (checked.find.memorySafety p before (childPC base .find) after _ entry completed).1 source sourceIn
    cases source with
    | caller e =>
      constructor
      · intro a n hit i fit
        change e.read = some (a, n) at hit
        obtain ⟨_, loan, readable⟩ := grant.2.2.1 a n hit
        exact ⟨loan.elim (fun h => stackRead _ (h i fit)) (fun h => tableRead _ (h i fit)), readable i fit⟩
      · intro a n hit i fit
        change e.write = some (a, n) at hit
        obtain ⟨_, loan, writable⟩ := grant.2.2.2 a n hit
        exact ⟨stackWrite _ (loan i fit), writable i fit⟩
    | child e =>
      constructor
      · intro a n hit i fit
        change e.data.map byteRead = some (a, n) at hit
        cases h : e.data with
        | none => simp [h] at hit
        | some addr =>
          simp only [h, Option.map_some, byteRead, Option.some.injEq, Prod.mk.injEq] at hit
          rcases hit with ⟨rfl, rfl⟩
          have zero : i = 0 := by omega
          subst i
          have got := grant.2 addr h
          simpa using (show Readable p s addr ∧ p.readable addr from ⟨inputRead addr got.1, got.2⟩)
      · intro a n hit
        change (none : Option (Address × Nat)) = some (a, n) at hit
        contradiction


theorem find_call_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s)) :
    ∃ trace u, Replay base (link s) s trace u ∧ Cursor p s base 26 u ∧ SpillIntact p s u ∧
      u.regs.get? .x9 = some (lookup s) ∧ u.regs.get? .x18 = some (node s) ∧
      (∃ before, before.mem = (spillMemory p s 13).mem ∧
        before.regs.get? .x10 = some (lookup s) ∧ before.regs.get? .x11 = some (node s) ∧
        Discv5.CandidateFind.RISCV64.Returned p before u ∧
        (∀ a, (lookupLoan s).Contains a → (view p u).byteAt a = (view p s).byteAt a)) ∧ trace.length ≤ 5233 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨prefixTrace, t, run, cursor, keepLookup, keepNode, ret, mem, savedRegs, prefixBound, prefixGranted⟩ := compare_call_granted entry checked
  rw [if_neg distinct] at ret
  have known : Gpr.x10.read (prepared base 22 t) = some 0 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  let a := jumpTo t (sitePC base 23)
  obtain ⟨branchRun, ca⟩ :=
    cursor.branchAt (j := (23 : SiteIndex)) entry .x10 0 false false 150 known rfl rfl rfl
  let b := writeAdvance base 23 a .x10 (lookup s) (sitePC base 24)
  obtain ⟨first, cb⟩ :=
    ca.moveAt (j := (24 : SiteIndex)) entry .x10 .x9 (lookup s)
      (by simpa [prepared, jumpTo, Gpr.read, read_put_other] using keepLookup) rfl rfl
  let c := writeAdvance base 24 b .x11 (node s) (sitePC base 25)
  obtain ⟨second, cc⟩ :=
    cb.moveAt (j := (25 : SiteIndex)) entry .x11 .x18 (node s)
      (by simpa [prepared, jumpTo, writeAdvance, Gpr.read, Gpr.write, read_put_other] using keepNode) rfl rfl
  let before := enterChild base 58 .find c
  obtain ⟨jump, f, pc, returnReg, _⟩ :=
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
  have child := find_entry entry f pc callA0 callA1 sp returnReg
    (lookup_count_before_find entry memBefore callA0) savedBefore
  obtain ⟨out, trace, executed, _⟩ := child_terminates (base := base) checked .find p child
  have childBound : trace.length ≤ 4915 := by
    cases executed with
    | find call =>
      have limit := (checked.find.termination p before (childPC base .find) child).2 out _ call.1
      simpa [Discv5.CandidateFind.RISCV64.bound, Discv5.Reference.CandidateFind.capacity] using limit
  obtain ⟨result, abi, outside, metadata⟩ := find_returns checked child executed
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
  have step : Replay base (link s) before trace out := by
    have joined := Replay.child .find 58 (by decide +kernel) pc nonstop returnReg executed resume (.done out)
    simpa only [List.append_nil] using joined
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
  refine ⟨_, out, ((((run.append branchRun).append first).append second).append jump).append step,
    ⟨f.find entry abi.2.2.2 childStackFits outside metadata, resume, abi.2.1.trans sp⟩, restore, ?_, ?_,
    ⟨before, memBefore, callA0, callA1, result, ?_⟩, ?_, ?_⟩
  · exact (abi.2.2.1 2 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepLookup)
  · exact (abi.2.2.1 3 (by decide)).trans (by
      simpa [savedGpr, before, c, b, a, jumpTo, writeAdvance, prepared, enterChild, Gpr.write,
        read_put_other] using keepNode)
  · intro addr inside
    have apart : ¬ Discv5.CandidateFind.RISCV64.OwnsSpill p before (p.physical addr) := by
      rintro ⟨x, onChild, alias⟩
      have writeChild : (childStack s).Contains x := childStackFits ▸ onChild
      have separate : x ≠ addr := fun hit => entry.stackSeparate addr (.inr (hit ▸ writeChild)) inside
      exact entry.platform.backingSeparate x addr separate (.inr (.inl writeChild))
        (.inl (.inr (.inr (.inr (.inl inside))))) alias.symm
    change (out.mem[(p.physical addr).toNat]?).getD 0 = _
    rw [outside _ apart]
    exact lookup_byte_before_find entry memBefore inside

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (((((earlier | rfl) | rfl) | rfl) | rfl) | childEvent)
    · exact prefixGranted event earlier
    · exact plain_data_granted p s _ base 22 rfl rfl
    · exact plain_data_granted p s _ base 23 rfl rfl
    · exact plain_data_granted p s _ base 24 rfl rfl
    · exact plain_data_granted p s _ base 25 rfl rfl
    · apply find_data_granted checked child ?_ ?_ ?_ ?_ executed event childEvent
      · intro addr own
        exact .inr (.inr (.inr (.inr (.inr (childStackFits ▸ own)))))
      · intro addr own
        exact .inr (.inl (childStackFits ▸ own))
      · intro addr own
        change (Discv5.CandidateFind.RISCV64.tableLoan before).Contains addr at own
        have table : (lookupLoan s).Contains addr := by
          simpa [Discv5.CandidateFind.RISCV64.tableLoan, Discv5.CandidateFind.RISCV64.lookup,
            callA0, lookupLoan] using own
        exact .inr (.inr (.inr (.inl table)))
      · intro addr own
        rcases own with table | needle
        · change (Discv5.CandidateFind.RISCV64.tableLoan before).Contains addr at table
          have table : (lookupLoan s).Contains addr := by
            simpa [Discv5.CandidateFind.RISCV64.tableLoan, Discv5.CandidateFind.RISCV64.lookup,
              callA0, lookupLoan] using table
          exact .inr (.inr (.inr (.inl table)))
        · change (Discv5.CandidateFind.RISCV64.needleLoan before).Contains addr at needle
          have needle : (⟨node s, 32⟩ : Region).Contains addr := by
            simpa [Discv5.CandidateFind.RISCV64.needleLoan, Discv5.CandidateFind.RISCV64.needle,
              callA1, Discv5.Reference.CandidateFind.identifierSize] using needle
          exact .inr (.inr (.inl (node_id_contains needle)))


theorem reject_duplicate_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (duplicate : alreadyKnown (readNode (view p s) (node s)) (active p s s) = true) :
    ∃ trace u, Replay base (link s) s trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧ KnownTable p s u ∧ trace.length ≤ 5250 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨first, t, run, cursor, spills, _, _, ⟨before, memory, lookupReg, nodeReg, ret, table⟩, prefixBound, prefixGranted⟩ :=
    find_call_granted entry checked distinct
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg ret
  have branchTest : ((v == 0#64) == false) = true := by
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 t) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  obtain ⟨branchRun, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 v false true 140 known rfl branchTest rfl
  obtain ⟨last, u, exit, frame, pc, result, sp, saved, unmoved, exitLength, exitGranted⟩ :=
    rejected_exit_granted entry branchDone (spills.same rfl)
  refine ⟨_, u, (run.append branchRun).append exit, frame, pc, result, sp, saved, KnownTable.same table unmoved, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, exitLength]
    omega
  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (earlier | rfl) | tail
    · exact prefixGranted event earlier
    · exact plain_data_granted p s _ base 26 rfl rfl
    · exact exitGranted event tail


private theorem scan_count_data_granted {p : Placement} {s current : Machine} {base : Address}
    (entry : Entry p s base) (known : current.regs.get? .x9 = some (lookup s)) :
    DataGranted p s (observation current base 27) := by
  have read : (observation current base 27).read = some (lookup s + 48#64, 8) := by
    change some ((current.regs.get? .x9).getD 0 + (48#12).signExtend 64, 8) = _
    rw [known]
    rfl
  have write : (observation current base 27).write = none := rfl
  constructor
  · intro addr width got i fit
    rw [read] at got
    have same := Option.some.inj got
    cases same
    have own : Readable p s (lookup s + 48#64 + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry i fit)))))
    exact ⟨own, (entry.platform.readGrant _ own).1⟩
  · intro addr width impossible
    rw [write] at impossible
    contradiction

theorem scan_setup_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false) :
    ∃ trace u, Replay base (link s) s trace u ∧ ScanCursor p s base 29 0 u ∧ trace.length ≤ 5236 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨first, t, run, cursor, spills, x9, x18, ⟨before, memory, lookupReg, nodeReg, ret, table⟩, prefixBound, prefixGranted⟩ :=
    find_call_granted entry checked distinct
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
  refine ⟨_, _, ((run.append branchRun).append read).append clear,
    ⟨cc, spills.same rfl, KnownTable.same table rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x9
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x18
  · simp [Gpr.write, writeAdvance, read_put_other, read_put]
  · change _ = some (BitVec.ofNat 64 (count p s s))
    simp [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
    exact bytes

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with ((earlier | rfl) | rfl) | rfl
    · exact prefixGranted event earlier
    · exact plain_data_granted p s _ base 26 rfl rfl
    · apply scan_count_data_granted entry
      change (jumpTo t (sitePC base 27)).regs.get? .x9 = _
      unfold jumpTo
      exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans x9)
    · exact plain_data_granted p s _ base 28 rfl rfl


theorem closer_data_granted {p : Placement} {s before after : Machine} {base : Address} {trace : List Access}
    (checked : Checked) (entry : Discv5.Requirements.Closer.RISCV64.Entry (view p before) before)
    (lift : ∀ a, Discv5.Model.Closer.RISCV64.authorized (Discv5.Requirements.Closer.RISCV64.leftExtent before) (Discv5.Requirements.Closer.RISCV64.rightExtent before) (Discv5.Requirements.Closer.RISCV64.targetExtent before) a → Readable p s a)
    (run : ChildRun base .closer before trace after) : ∀ e ∈ trace, DataGranted p s e := by
  cases run with
  | closer completed =>
    intro event included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have grants := (checked.closer.memorySafety (view p before) before entry).2 after _ completed
    constructor
    · intro addr n read i fit
      change source.data.map byteRead = some (addr, n) at read
      cases data : source.data with
      | none => simp [data] at read
      | some value =>
        simp only [data, Option.map_some, byteRead, Option.some.injEq, Prod.mk.injEq] at read
        rcases read with ⟨rfl, rfl⟩
        have zero : i = 0 := by omega
        subst i
        simp only [show BitVec.ofNat 64 0 = 0 from rfl, BitVec.add_zero]
        have member : value ∈ (List.filterMap Discv5.Model.Closer.RISCV64.Observation.data _) :=
          List.mem_filterMap.mpr ⟨source, sourceIn, data⟩
        have granted := grants.1 value member
        simpa using (show Readable p s value ∧ p.readable value from ⟨lift value granted.1, granted.2⟩)
    · intro addr n write
      change (none : Option (Address × Nat)) = some (addr, n) at write
      contradiction



open Discv5.CandidateFind.RISCV64 (lowProduct scale_product)

theorem closer_setup_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (more : i < count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 36 i u ∧
      u.regs.get? .x10 = some (node s) ∧ u.regs.get? .x11 = some (slot s i) ∧
      u.regs.get? .x12 = some (lookup s) ∧ trace.length = 7 ∧ (∀ e ∈ trace, DataGranted p s e) := by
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
  refine ⟨_, _, (((((a.append b).append c).append d).append e).append f).append g,
    ⟨cg, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]

  · simp [List.length_append]

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact plain_data_granted p s _ base 29 rfl rfl
    · exact plain_data_granted p s _ base 30 rfl rfl
    · exact plain_data_granted p s _ base 31 rfl rfl
    · exact plain_data_granted p s _ base 32 rfl rfl
    · exact plain_data_granted p s _ base 33 rfl rfl
    · exact plain_data_granted p s _ base 34 rfl rfl
    · exact plain_data_granted p s _ base 35 rfl rfl


private theorem linked_closer_result_trace {p : Placement} {s t : Machine} {base : Address} {i : Nat}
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


theorem closer_call_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (more : i < count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 37 i u ∧
      u.regs.get? .x10 = some (closerBit p s i) ∧ trace.length ≤ 395 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  obtain ⟨trace, atCall, setup, state, left, right, target, setupLength, setupGranted⟩ := closer_setup_granted entry start more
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
  obtain ⟨u, callTrace, run, done⟩ := child_terminates (base := base) checked .closer p grant
  have childBound : callTrace.length ≤ 387 := by
    cases run with
    | closer call =>
      have limit := (checked.closer.termination (view p before) before grant).2 u _ call.1
      simpa using limit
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
  have step : Replay base (link s) before callTrace u := by
    have joined := Replay.child .closer 92 (by decide +kernel) pc nonstop linkReg run done (.done u)
    simpa only [List.append_nil] using joined
  obtain ⟨returned, kept⟩ := closer_returns checked grant run
  have known : KnownTable p s before := state.table.same mem
  refine ⟨_, u, (setup.append edge).append step,
    ⟨⟨frame_closer frame kept, done, (kept.registers .x2 rfl).trans sp⟩,
      state.spills.same (kept.memory.trans mem), known.same kept.memory, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (kept.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans state.lookupReg)
  · exact (kept.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans state.nodeReg)
  · exact (kept.registers .x19 rfl).trans ((untouched .x19 (by decide) (by decide) (by decide)).trans state.indexReg)
  · exact (kept.registers .x20 rfl).trans ((untouched .x20 (by decide) (by decide) (by decide)).trans state.countReg)
  · change u.regs.get? .x10 = some (Discv5.Requirements.Closer.RISCV64.referenceResult (view p before) before) at returned
    rw [linked_closer_result_trace entry known frame fit a0 a1 a2] at returned
    exact returned

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, setupLength]
    omega

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (earlier | rfl) | childEvent
    · exact setupGranted event earlier
    · exact plain_data_granted p s _ base 36 rfl rfl
    · apply closer_data_granted checked grant ?_ run event childEvent
      intro addr authorized
      change Discv5.Model.Closer.RISCV64.authorized (Discv5.Requirements.Closer.RISCV64.leftExtent before)
        (Discv5.Requirements.Closer.RISCV64.rightExtent before) (Discv5.Requirements.Closer.RISCV64.targetExtent before) addr at authorized
      simp only [Discv5.Model.Closer.RISCV64.authorized, Discv5.Requirements.Closer.RISCV64.leftExtent,
        Discv5.Requirements.Closer.RISCV64.rightExtent, Discv5.Requirements.Closer.RISCV64.targetExtent,
        Discv5.Model.Closer.RISCV64.left, Discv5.Model.Closer.RISCV64.right,
        Discv5.Model.Closer.RISCV64.target, a0, a1, a2, Option.getD_some] at authorized
      rcases authorized with node | slot | target
      · exact .inr (.inr (.inl (node_id_contains node)))
      · exact .inr (.inr (.inr (.inl (slot_id_inside entry fit slot))))
      · exact .inr (.inr (.inr (.inl (lookup_id_inside target))))


private theorem cursor_jump_trace {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {first last : SiteIndex} (start : ScanCursor p s base first i t)
    (cursor : Cursor p s base last (jumpTo t (sitePC base last))) :
    ScanCursor p s base last i (jumpTo t (sitePC base last)) := by
  refine ⟨cursor, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.countReg


theorem scan_end_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (same : i = count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 40 i u ∧ trace.length = 1 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 (count p s s)).toNat)
      else decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
    subst i
    simp
  obtain ⟨step, cursor⟩ :=
    start.cursor.orderAt (j := (40 : SiteIndex)) entry .x19 .x20 _ _ false true 32
      (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
      (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl test rfl
  exact ⟨_, _, step, cursor_jump_trace start cursor, rfl, by intro e h; simp only [List.mem_singleton] at h; subst e; exact plain_data_granted p s _ base 29 rfl rfl⟩

private theorem scan_hit_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = true) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 40 i u ∧ trace.length = 1 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (40 : SiteIndex)) entry .x10 (closerBit p s i) false true 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  exact ⟨_, _, step, cursor_jump_trace start cursor, rfl, by intro e h; simp only [List.mem_singleton] at h; subst e; exact plain_data_granted p s _ base 37 rfl rfl⟩

private theorem scan_miss_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = false) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 29 (i + 1) u ∧ trace.length = 3 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (38 : SiteIndex)) entry .x10 (closerBit p s i) false false 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  have moved := cursor_jump_trace start cursor
  obtain ⟨add, next⟩ :=
    cursor.addAt (j := (39 : SiteIndex)) entry .x19 .x19 (BitVec.ofNat 64 i) 1
      (by simpa [prepared, Gpr.read, read_put_other] using moved.indexReg) rfl rfl
  obtain ⟨back, done⟩ := next.jumpAt (j := (29 : SiteIndex)) entry (-30) rfl rfl
  refine ⟨_, _, (step.append add).append back,
    ⟨done, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simp [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other, read_put]
    exact (BitVec.ofNat_add ..).symm
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg
  · simp [List.length_append]
  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (rfl | rfl) | rfl
    · exact plain_data_granted p s _ base 37 rfl rfl
    · exact plain_data_granted p s _ base 38 rfl rfl
    · exact plain_data_granted p s _ base 39 rfl rfl

theorem scan_order_granted {p : Placement} {s t : Machine} {base : Address} {i fuel : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (remaining : i + fuel = count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧
      ScanCursor p s base 40 (remainingPosition p s i fuel) u ∧ trace.length ≤ 398 * fuel + 1 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  induction fuel generalizing i t with
  | zero =>
    obtain ⟨trace, u, run, out, size, grant⟩ := scan_end_granted entry start (by omega)
    exact ⟨trace, u, run, by simpa [remainingPosition, List.range'] using out, by omega, grant⟩
  | succ fuel ih =>
    obtain ⟨_, u, head, inspected, returned, headBound, headGranted⟩ := closer_call_granted entry checked start (by omega)
    cases decision : nearerAt p s i with
    | true =>
      obtain ⟨_, v, hit, out, hitLength, hitGranted⟩ := scan_hit_granted entry inspected returned decision
      refine ⟨_, v, head.append hit, by simpa [remainingPosition, List.range'_succ, List.takeWhile, decision] using out, ?_, ?_⟩
      simp only [List.length_append, hitLength]
      omega
      intro event included
      rcases List.mem_append.mp included with early | later
      · exact headGranted event early
      · exact hitGranted event later
    | false =>
      obtain ⟨_, v, miss, next, missLength, missGranted⟩ := scan_miss_granted entry inspected returned decision
      obtain ⟨_, w, tail, out, tailBound, tailGranted⟩ := ih next (by omega)
      have index : remainingPosition p s i (fuel + 1) = remainingPosition p s (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, decision]
        omega
      refine ⟨_, w, (head.append miss).append tail, index.symm ▸ out, ?_, ?_⟩
      simp only [List.length_append, missLength]
      omega

      intro event included
      simp only [List.mem_append] at included
      rcases included with (early | middle) | later
      · exact headGranted event early
      · exact missGranted event middle
      · exact tailGranted event later


theorem capacity_gate_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 40 i t) (within : i ≤ count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧
      (if i < capacity then ShiftRegisters p s base 45 i (shiftTop p s) u ∧ KnownTable p s u
      else Cursor p s base 72 u ∧ SpillIntact p s u ∧ KnownTable p s u) ∧ trace.length ≤ 5 ∧ (∀ e ∈ trace, DataGranted p s e) := by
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
  by_cases allow : i < capacity
  · have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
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
      refine ⟨_, _, (((load.append gate).append limit).append cap).append adjust, ?_, by simp [List.length_append], ?_⟩
      rw [if_pos allow]
      refine ⟨⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
      · simp [shiftTop, full, capacity, Discv5.Reference.CandidateFind.capacity, prepared, Gpr.write,
          writeAdvance, read_put_other, read_put]
      · intro event included
        simp only [List.mem_append, List.mem_singleton] at included
        rcases included with (((rfl | rfl) | rfl) | rfl) | rfl
        · exact plain_data_granted p s _ base 40 rfl rfl
        · exact plain_data_granted p s _ base 41 rfl rfl
        · exact plain_data_granted p s _ base 42 rfl rfl
        · exact plain_data_granted p s _ base 43 rfl rfl
        · exact plain_data_granted p s _ base 44 rfl rfl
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
      refine ⟨_, _, ((load.append gate).append limit).append cap, ?_, by simp [List.length_append], ?_⟩
      rw [if_pos allow]
      refine ⟨⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
      · simpa [shiftTop, Nat.min_eq_left below, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg
      · intro event included
        simp only [List.mem_append, List.mem_singleton] at included
        rcases included with ((rfl | rfl) | rfl) | rfl
        · exact plain_data_granted p s _ base 40 rfl rfl
        · exact plain_data_granted p s _ base 41 rfl rfl
        · exact plain_data_granted p s _ base 42 rfl rfl
        · exact plain_data_granted p s _ base 43 rfl rfl
  · have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
      change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = true
      rw [toNatI]
      exact decide_eq_true (Nat.le_of_not_gt allow)
    obtain ⟨gate, out⟩ := testCursor.orderAt (j := (72 : SiteIndex)) entry .x19 .x17 _ _ false true 98
      indexKnown limitKnown rfl test rfl
    refine ⟨_, _, load.append gate, by rw [if_neg allow]; exact ⟨out, start.spills.same rfl, start.table.same rfl⟩, by simp [List.length_append], ?_⟩
    intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with rfl | rfl
    · exact plain_data_granted p s _ base 40 rfl rfl
    · exact plain_data_granted p s _ base 41 rfl rfl


theorem reject_full_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false)
    (full : capacity ≤ remainingPosition p s 0 (count p s s)) :
    ∃ trace final, Replay base (link s) s trace final ∧ final.regs.get? .PC = some (link s) ∧
      trace.length ≤ 12000 ∧ KnownTable p s final ∧ (∀ e ∈ trace, DataGranted p s e) := by
  let index := remainingPosition p s 0 (count p s s)
  obtain ⟨_, start, setup, cursor, setupBound, setupGranted⟩ := scan_setup_granted entry checked distinct fresh
  obtain ⟨_, ordered, scan, next, scanBound, scanGranted⟩ := scan_order_granted entry checked cursor (fuel := count p s s) (by omega)
  have indexPure : index = position (identifier (view p s) (lookup s))
      (readNode (view p s) (node s)) (active p s s) := position_model p s
  have within : index ≤ count p s s := by
    rw [indexPure, ← active_length p s s]
    exact position_bound _ _ _
  obtain ⟨_, gated, gate, onward, gateBound, gateGranted⟩ := capacity_gate_granted entry next within
  have denied : ¬ index < capacity := Nat.not_lt.mpr full
  rw [if_neg denied] at onward
  obtain ⟨_, final, exit, _, pc, _, _, _, mem, exitLength, exitGranted⟩ :=
    rejected_exit_granted entry onward.1 onward.2.1
  refine ⟨_, final, ((setup.append scan).append gate).append exit, pc, ?_, onward.2.2.same mem, ?_⟩
  · simp only [List.length_append, exitLength]
    have bound := entry.countLimit
    change count p s s ≤ 16 at bound
    omega
  · intro event included
    simp only [List.mem_append] at included
    rcases included with ((early | ordered) | gated) | last
    · exact setupGranted event early
    · exact scanGranted event ordered
    · exact gateGranted event gated
    · exact exitGranted event last


theorem copy_data_granted {p : Placement} {s before after : Machine} {base : Address} {trace : List Access}
    (checked : Checked) (entry : Discv5.Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) before)
    (readLift : ∀ a, (Discv5.Copy.RISCV64.input before).Contains a → Readable p s a)
    (writeLift : ∀ a, (Discv5.Copy.RISCV64.output before).Contains a → Writable s a)
    (run : ChildRun base .copy before trace after) : ∀ e ∈ trace, DataGranted p s e := by
  cases run with
  | copy completed =>
    intro event included
    obtain ⟨source, sourceIn, rfl⟩ := List.mem_map.mp included
    have grants := checked.copy.memorySafety (copyPlacement p) (childPC base .copy) before after _ entry completed
    constructor
    · intro addr n read i fit
      change source.read.map byteRead = some (addr, n) at read
      cases data : source.read with
      | none => simp [data] at read
      | some value =>
        simp only [data, Option.map_some, byteRead, Option.some.injEq, Prod.mk.injEq] at read
        rcases read with ⟨rfl, rfl⟩
        have zero : i = 0 := by omega
        subst i
        have member : value ∈ (List.filterMap Discv5.Copy.RISCV64.Access.read _) :=
          List.mem_filterMap.mpr ⟨source, sourceIn, data⟩
        have granted := grants.2.1 value member
        simpa using (show Readable p s value ∧ p.readable value from ⟨readLift value granted.1, granted.2⟩)
    · intro addr n write i fit
      change source.write.map byteRead = some (addr, n) at write
      cases data : source.write with
      | none => simp [data] at write
      | some value =>
        simp only [data, Option.map_some, byteRead, Option.some.injEq, Prod.mk.injEq] at write
        rcases write with ⟨rfl, rfl⟩
        have zero : i = 0 := by omega
        subst i
        have member : value ∈ (List.filterMap Discv5.Copy.RISCV64.Access.write _) :=
          List.mem_filterMap.mpr ⟨source, sourceIn, data⟩
        have granted := grants.2.2.1 value member
        simpa using (show Writable s value ∧ p.writable value from ⟨writeLift value granted.1, granted.2⟩)


private theorem inputBytes_byte_trace {p : Placement} {s : Machine} {a : Address} {n j : Nat} (h : j < n) :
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


theorem run_copy_granted {p : Placement} {s before : Machine} {base src dst : Address} {offset n : Nat}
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
    ∃ trace after, Replay base (link s) before trace after ∧
      after.regs.get? .PC = some (resumePC base offset) ∧ CopyEffect p s before after src dst n ∧ trace.length = 7 * n + 2 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  have alignment : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have low := entry.stackBelow
    have aligned := entry.stackAligned
    omega
  have child := copy_entry entry frame linked atPC toReg fromReg lengthReg returnReg ⟨_, stack, alignment⟩
    width srcFit dstFit disjoint reads (fun a ha => .inr (.inr (writes a ha)))
  obtain ⟨after, trace, call, done⟩ := child_terminates (base := base) checked .copy p child
  have childLength : trace.length = 7 * n + 2 := by
    cases call with
    | copy called =>
      have size : (Discv5.Copy.RISCV64.output before).size = n := by
        simp [Discv5.Copy.RISCV64.output, Discv5.Copy.RISCV64.count, lengthReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      have exactLen := (checked.copy.termination (copyPlacement p) (childPC base .copy) before child).2.1 after _ called
      simpa [size] using exactLen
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
  refine ⟨trace, after, run, done, ⟨frame.copy kept metadata inTable outside, sp, kept.protectedRegisters, ?_, ?_⟩, childLength, ?_⟩
  · intro j fit
    have same := congrArg (fun bytes : List (BitVec 8) => bytes[j]?) exactBytes
    dsimp only at same
    rw [inputBytes_byte_trace fit, inputBytes_byte_trace fit] at same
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

  · apply copy_data_granted checked child ?_ ?_ call
    · intro address inside
      change (Discv5.Copy.RISCV64.input before).Contains address at inside
      simp only [Discv5.Copy.RISCV64.input, source, size] at inside
      exact reads address inside
    · intro address inside
      change (Discv5.Copy.RISCV64.output before).Contains address at inside
      simp only [Discv5.Copy.RISCV64.output, pointer, size] at inside
      exact .inr (.inr (writes address inside))


private theorem dec_index_trace {j : Nat} (positive : 0 < j) :
    BitVec.ofNat 64 j + (-1#12).signExtend 64 = BitVec.ofNat 64 (j - 1) := by
  have step : BitVec.ofNat 64 j = BitVec.ofNat 64 (j - 1) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  rw [step, BitVec.add_assoc]
  exact BitVec.add_zero _


theorem shift_step_granted {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 45 i j t) (more : i < j) (fit : j < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 45 i (j-1) u ∧
      (∀ k < 112, (view p u).byteAt (slot s j + BitVec.ofNat 64 k) =
        (view p t).byteAt (slot s (j-1) + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slot s j,112⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length = 796 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  let index := BitVec.ofNat 64 i
  let current := BitVec.ofNat 64 j
  let previous := BitVec.ofNat 64 (j-1)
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
  have dec : current + (-1#12).signExtend 64 = previous := dec_index_trace (by omega)
  obtain ⟨d, cd⟩ := cc.multiplyAt (j := (49 : SiteIndex)) entry .x11 .x20 .x17 previous 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put] using congrArg some dec)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (50 : SiteIndex)) entry .x11 .x11 .x9
      (BitVec.ofNat 64 ((j-1) * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, previous, scale_product _ previousFit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨f, cf⟩ := ce.addAt (j := (51 : SiteIndex)) entry .x11 .x11
      (BitVec.ofNat 64 ((j-1) * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (52 : SiteIndex)) entry .x10 .x11 (slot s (j-1)) 112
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
  let t50 := writeAdvance base 49 t49 .x11 (BitVec.ofNat 64 ((j-1) * 112) + lookup s) (sitePC base 50)
  let t51 := writeAdvance base 50 t50 .x11 ((BitVec.ofNat 64 ((j-1) * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 51)
  let t52 := writeAdvance base 51 t51 .x10 (slot s (j-1) + (112#12).signExtend 64) (sitePC base 52)
  let t53 := writeAdvance base 52 t52 .x12 (0 + (112#12).signExtend 64) (sitePC base 53)
  let copyStart := enterChild base 144 .copy t53
  have gotDst : copyStart.regs.get? .x10 = some (slot s j) := by
    simp [copyStart, t53, t52, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, slot_succ, sourceSame]
  have gotSrc : copyStart.regs.get? .x11 = some (slot s (j-1)) := by
    simp [copyStart, t53, t52, t51, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  have gotLen : copyStart.regs.get? .x12 = some (BitVec.ofNat 64 112) := by
    simp [copyStart, t53, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have gotSp : copyStart.regs.get? .x2 = some (callerStack s).base := by
    simpa [copyStart, enterChild, read_put_other] using ch.stack
  obtain ⟨trace, u, call, at54, copied, callLength, callGranted⟩ :=
    run_copy_granted entry checked frame (by decide +kernel : (144, Callee.copy) ∈ calls)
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
  refine ⟨_, _, ((prefixRun.append edge).append call).append back,
    ⟨out, ?_, ?_, ?_, ?_, ?_⟩, copied.writes, copied.outside, ?_, ?_⟩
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

  · simp [prefixRun, List.length_append, callLength]

  · intro event included
    simp only [prefixRun, List.mem_append, List.mem_singleton] at included
    rcases included with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | child) | rfl
    · exact plain_data_granted p s _ base 45 rfl rfl
    · exact plain_data_granted p s _ base 46 rfl rfl
    · exact plain_data_granted p s _ base 47 rfl rfl
    · exact plain_data_granted p s _ base 48 rfl rfl
    · exact plain_data_granted p s _ base 49 rfl rfl
    · exact plain_data_granted p s _ base 50 rfl rfl
    · exact plain_data_granted p s _ base 51 rfl rfl
    · exact plain_data_granted p s _ base 52 rfl rfl
    · exact plain_data_granted p s _ base 53 rfl rfl
    · exact callGranted event child
    · exact plain_data_granted p s _ base 54 rfl rfl


private theorem shift_end_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ShiftRegisters p s base 45 i i t) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 55 i i u ∧ Shifted p s t u i i ∧ trace.length = 1 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  let index := BitVec.ofNat 64 i
  have test : (if false then decide (index.toNat < index.toNat) else decide (index.toNat ≤ index.toNat)) = true := by
    simp
  obtain ⟨run, cursor⟩ := start.cursor.orderAt (j := (55 : SiteIndex)) entry .x19 .x20 index index false true 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl test rfl
  refine ⟨_, _, run, ⟨cursor, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.nextReg
  · constructor
    · intro k fit j fj
      rw [if_neg (by omega)]
      rfl
    · intros
      rfl
  · intro event included
    simp only [List.mem_singleton] at included
    subst event
    exact plain_data_granted p s _ base 45 rfl rfl

theorem shift_loop_granted {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i j t)
    (within : i ≤ j) (fit : j < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 55 i i u ∧ Shifted p s t u i j ∧ trace.length = 796 * (j - i) + 1 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    by_cases done : j = i
    · subst j
      simpa using shift_end_granted entry start
    obtain ⟨headTrace, u, head, again, write, frame, headLength, headGranted⟩ := shift_step_granted entry checked start (by omega) fit
    obtain ⟨tailTrace, v, tail, terminal, shifted, tailLength, tailGranted⟩ := ih (j-1) (by omega) again (by omega) (by omega)
    refine ⟨_, v, head.append tail, terminal, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro k fits byte byteFit
      rw [shifted.slots k fits byte byteFit]
      by_cases top : j = k
      · subst k
        rw [if_neg (by omega : ¬(i < j ∧ j ≤ j-1)), if_pos ⟨by omega, Nat.le_refl _⟩]
        exact write byte byteFit
      · have sameIndex : (if i < k ∧ k ≤ j-1 then k-1 else k) =
            (if i < k ∧ k ≤ j then k-1 else k) := by
          by_cases index : i < k ∧ k ≤ j
          · rw [if_pos index, if_pos ⟨index.1, by omega⟩]
          · rw [if_neg index, if_neg (by omega)]
        rw [sameIndex]
        let source := if i < k ∧ k ≤ j then k - 1 else k
        have valid : source < capacity := by dsimp [source]; split <;> omega
        have distinct : j ≠ source := by dsimp [source]; split <;> omega
        apply slotByte_mem
        have inside : (⟨slot s source, 112⟩ : Region).Contains (slot s source + BitVec.ofNat 64 byte) :=
          offset_in_region (slot_valid entry valid) byteFit
        exact frame _ (fun hit => slot_disjoint entry fit valid distinct _ hit inside)
          (.inr (.inr (.inr (slot_in_table entry valid inside))))
    · intro a outside readable
      exact (shifted.outside a (fun k left right => outside k left (by omega)) readable).trans
        (frame a (outside j (by omega) (by omega)) readable)

    · simp only [List.length_append, headLength, tailLength]
      omega

    · intro event included
      rcases List.mem_append.mp included with early | later
      · exact headGranted event early
      · exact tailGranted event later


theorem install_copy_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 55 i i t) (fit : i < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 63 i u ∧
      (∀ j < 104, (view p u).byteAt (slot s i + BitVec.ofNat 64 j) = (view p t).byteAt (node s + BitVec.ofNat 64 j)) ∧
      (∀ a, ¬(⟨slot s i,104⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length = 738 ∧ (∀ e ∈ trace, DataGranted p s e) := by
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
  obtain ⟨trace, u, call, at63, copied, callLength, callGranted⟩ :=
    run_copy_granted entry checked frame (by decide +kernel : (172, Callee.copy) ∈ calls) pc dst src length returnReg sp
      (by decide) entry.nodeValid dstValid apart (fun _ own => .inr (.inr (.inl own))) table
  have path := ((((((a.append b).append c).append d).append e).append f).append g).append edge
  have after : Cursor p s base 63 u := ⟨copied.frame, at63, copied.stack.trans sp⟩
  refine ⟨_, u, path.append call,
    ⟨after, copied.keepSpills entry table (start.spills.same rfl), ?_, ?_⟩,
    copied.writes, copied.outside, ?_, ?_⟩
  · rw [copied.registers .x9 rfl]
    simpa [before, t62, t61, t60, t59, t58, t57, t56, enterChild, prepared, Gpr.write, writeAdvance,
      read_put_other] using start.lookupReg
  · rw [copied.registers .x21 rfl]
    simp [before, t62, t61, t60, t59, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]

  · simp [path, List.length_append, callLength]

  · intro event included
    simp only [path, List.mem_append, List.mem_singleton] at included
    rcases included with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | child)
    · exact plain_data_granted p s _ base 55 rfl rfl
    · exact plain_data_granted p s _ base 56 rfl rfl
    · exact plain_data_granted p s _ base 57 rfl rfl
    · exact plain_data_granted p s _ base 58 rfl rfl
    · exact plain_data_granted p s _ base 59 rfl rfl
    · exact plain_data_granted p s _ base 60 rfl rfl
    · exact plain_data_granted p s _ base 61 rfl rfl
    · exact plain_data_granted p s _ base 62 rfl rfl
    · exact callGranted event child


open Discv5.Bucket.RISCV64 (patchWord)

theorem clear_slot_state_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 63 i t) (fit : i < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 64 i u ∧
      mappedBytes (view p u) (slot s i + 104#64) 8 = 0 ∧
      (∀ a, ¬(⟨slot s i + 104#64,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length = 1 ∧ (∀ e ∈ trace, DataGranted p s e) := by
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
  refine ⟨_, u, run, ⟨cursor, spills, ?_, ?_⟩, patch_mapped_bytes entry 0 width (slot_state_aligned entry fit), memoryFrame, rfl, ?_⟩
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.lookupReg
  · simpa [u, storage, prepared, read_put_other, Discv5.Bucket.RISCV64.word_regs] using ready.slotReg

  · intro event included
    simp only [List.mem_singleton] at included
    subst event
    constructor
    · intro a n impossible
      change (none : Option (Address × Nat)) = some (a, n) at impossible
      contradiction
    · intro a n hit i fits
      change some ((t.regs.get? .x21).getD 0 + (104#12).signExtend 64, 8) = some (a,n) at hit
      rw [ready.slotReg] at hit
      have eq := Option.some.inj hit
      cases eq
      have own := width i fits
      exact ⟨own, (entry.platform.writeGrant _ own).1⟩


private theorem commit_count_read_granted {p : Placement} {s current : Machine} {base : Address}
    (entry : Entry p s base) (known : current.regs.get? .x9 = some (lookup s)) :
    DataGranted p s (observation current base 64) := by
  have read : (observation current base 64).read = some (lookup s + 48#64, 8) := by
    change some ((current.regs.get? .x9).getD 0 + (48#12).signExtend 64, 8) = _
    rw [known]
    rfl
  have write : (observation current base 64).write = none := rfl
  constructor
  · intro addr width got i fit
    rw [read] at got
    have same := Option.some.inj got
    cases same
    have own : Readable p s (lookup s + 48#64 + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry i fit)))))
    exact ⟨own, (entry.platform.readGrant _ own).1⟩
  · intro addr width impossible
    rw [write] at impossible
    contradiction


private theorem capped_count_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 69 i u ∧
      u.regs.get? .x5 = some (BitVec.ofNat 64 (incrementedCount p s)) ∧ u.mem = t.mem ∧ trace.length ≤ 5 ∧ (∀ e ∈ trace, DataGranted p s e) := by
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
  by_cases allowed : count p s s + 1 ≤ capacity
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = true := by
      change decide (added.toNat ≤ 16) = true
      rw [toNat]
      exact decide_eq_true allowed
    obtain ⟨run, out⟩ := l.orderAt (j := (69 : SiteIndex)) entry .x17 .x5 16 added false true 6 itsLimit amount rfl test rfl
    refine ⟨_, _, (((read.append inc).append limit).append run), ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl, by simp [List.length_append], ?_⟩
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · simp [incrementedCount, Nat.min_eq_left allowed, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other,
        read_put, BitVec.ofNat_add]
    · intro event included
      simp only [List.mem_append, List.mem_singleton] at included
      rcases included with ((rfl | rfl) | rfl) | rfl
      · exact commit_count_read_granted entry ready.lookupReg
      · exact plain_data_granted p s _ base 65 rfl rfl
      · exact plain_data_granted p s _ base 66 rfl rfl
      · exact plain_data_granted p s _ base 67 rfl rfl
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = false := by
      change decide (added.toNat ≤ 16) = false
      rw [toNat]
      exact decide_eq_false allowed
    obtain ⟨run, capped⟩ := l.orderAt (j := (68 : SiteIndex)) entry .x17 .x5 16 added false false 6 itsLimit amount rfl test rfl
    obtain ⟨move, out⟩ := capped.addAt (j := (69 : SiteIndex)) entry .x5 .zero 0 16 rfl rfl rfl
    refine ⟨_, _, (((read.append inc).append limit).append run).append move,
      ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl, by simp [List.length_append], ?_⟩
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · unfold incrementedCount
      rw [Nat.min_eq_right (Nat.le_of_not_ge allowed)]
      simp [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put]
      rfl

    · intro event included
      simp only [List.mem_append, List.mem_singleton] at included
      rcases included with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact commit_count_read_granted entry ready.lookupReg
      · exact plain_data_granted p s _ base 65 rfl rfl
      · exact plain_data_granted p s _ base 66 rfl rfl
      · exact plain_data_granted p s _ base 67 rfl rfl
      · exact plain_data_granted p s _ base 68 rfl rfl



private theorem commit_count_write_granted {p : Placement} {s current : Machine} {base : Address}
    (entry : Entry p s base) (known : current.regs.get? .x9 = some (lookup s)) :
    DataGranted p s (observation current base 69) := by
  have read : (observation current base 69).read = none := rfl
  have write : (observation current base 69).write = some (lookup s + 48#64, 8) := by
    change some ((current.regs.get? .x9).getD 0 + (48#12).signExtend 64, 8) = _
    rw [known]
    rfl
  constructor
  · intro addr width impossible
    rw [read] at impossible
    contradiction
  · intro addr width got i fit
    rw [write] at got
    have same := Option.some.inj got
    cases same
    have own : Writable s (lookup s + 48#64 + BitVec.ofNat 64 i) := .inr (.inr (count_span entry i fit))
    exact ⟨own, (entry.platform.writeGrant _ own).1⟩


theorem commit_count_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ trace u, Replay base (link s) t trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 1 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ j < 13, savedGpr u j = savedGpr s j) ∧
      count p s u = incrementedCount p s ∧
      (∀ a, ¬(⟨countAddress s,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length ≤ 23 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  obtain ⟨trace, before, cap, c, value, memory, capBound, capGranted⟩ := capped_count_granted entry ready previous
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
  obtain ⟨tail, u, last, frame, pc, ret, sp, saved, mem, tailLength, tailGranted⟩ :=
    exit_candidate_insert_granted entry exit.frame exit.pc exit.stack (intact.same (rfl : beforeExit.mem = at70.mem))
  refine ⟨_, u, (((cap.append write).append success).append jump).append last, frame, pc,
    ret.trans ?_, sp, saved, ?_, ?_, ?_, ?_⟩
  · simp [beforeExit, jumpTo, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · have data : mappedBytes (view p u) (countAddress s) 8 = BitVec.ofNat 64 (incrementedCount p s) := by
      have baseBytes := patch_mapped_bytes (t := prepared base 69 before) entry
        (BitVec.ofNat 64 (incrementedCount p s)) width aligned
      change mappedBytes (view p at70) (countAddress s) 8 = _ at baseBytes
      unfold view at baseBytes ⊢
      rw [show u.mem = at70.mem from mem]
      exact baseBytes
    rw [count, data, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have bound : incrementedCount p s ≤ 16 := Nat.min_le_right _ _
    omega
  · intro a outside legal
    exact (congrArg (fun m => m[(p.physical a).toNat]?) mem).trans (memoryFrame a outside legal)

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, tailLength]
    omega

  · intro event included
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with (((earlier | rfl) | rfl) | rfl) | tail
    · exact capGranted event earlier
    · exact commit_count_write_granted entry c.lookupReg
    · exact plain_data_granted p s _ base 70 rfl rfl
    · exact plain_data_granted p s _ base 71 rfl rfl
    · exact tailGranted event tail


theorem success_path_granted {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i (shiftTop p s) t)
    (table : KnownTable p s t) (within : i ≤ count p s s) (fit : i < capacity) :
    ∃ trace final, Replay base (link s) t trace final ∧ Frame p s final ∧
      final.regs.get? .PC = some (link s) ∧ final.regs.get? .x10 = some 1 ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ j < 13, savedGpr final j = savedGpr s j) ∧
      trace.length ≤ 13500 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  have top : i ≤ shiftTop p s := Nat.le_min.mpr ⟨within, by
    change i < 16 at fit
    change i ≤ 15
    omega⟩
  obtain ⟨shiftTrace, u, shifted, atInstall, shift, shiftLength, shiftGranted⟩ := shift_loop_granted entry checked start top (shift_top_lt p s)
  obtain ⟨copyTrace, v, installed, atClear, newNode, copyFrame, copyLength, copyGranted⟩ := install_copy_granted entry checked atInstall fit
  obtain ⟨clearTrace, w, cleared, atCommit, zero, clearFrame, clearLength, clearGranted⟩ := clear_slot_state_granted entry atClear fit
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
        (shift.outside a (fun k _ upper hit =>
          table_count_separate entry (Nat.lt_of_le_of_lt upper (shift_top_lt p s)) a here hit) (.inl grant)))
    exact congrArg (fun val : Option (BitVec 8) => val.getD 0) memory
  obtain ⟨commitTrace, final, committed, frame, pc, success, sp, saved, countFinal, commitFrame, commitBound, commitGranted⟩ :=
    commit_count_granted entry atCommit data
  refine ⟨_, final, ((shifted.append installed).append cleared).append committed, frame, pc, success, sp, saved, ?_, ?_⟩
  · simp only [List.length_append, shiftLength, copyLength, clearLength]
    have limit := shift_top_lt p s
    change shiftTop p s < 16 at limit
    omega
  · intro event included
    simp only [List.mem_append] at included
    rcases included with ((early | installed) | cleared) | committed
    · exact shiftGranted event early
    · exact copyGranted event installed
    · exact clearGranted event cleared
    · exact commitGranted event committed


theorem native_granted_witness {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Checked) :
    ∃ trace final, Replay base (link s) s trace final ∧ final.regs.get? .PC = some (link s) ∧
      trace.length ≤ 26000 ∧ (∀ e ∈ trace, DataGranted p s e) := by
  let isSelf := identifier (view p s) (localId p s) = identifier (view p s) (node s)
  let isKnown := alreadyKnown (readNode (view p s) (node s)) (active p s s)
  let index := remainingPosition p s 0 (count p s s)
  by_cases same : isSelf
  · obtain ⟨trace, final, run, _, pc, _, _, _, _, bound, granted⟩ := reject_local_granted entry checked same
    exact ⟨trace, final, run, pc, by omega, granted⟩
  by_cases known : isKnown = true
  · obtain ⟨trace, final, run, _, pc, _, _, _, _, bound, granted⟩ := reject_duplicate_granted entry checked same known
    exact ⟨trace, final, run, pc, by omega, granted⟩
  have fresh : isKnown = false := by cases h : isKnown <;> simp_all
  by_cases allowed : index < capacity
  · obtain ⟨_, start, setup, cursor, setupBound, setupGranted⟩ := scan_setup_granted entry checked same fresh
    obtain ⟨_, ordered, scan, next, scanBound, scanGranted⟩ := scan_order_granted entry checked cursor (fuel := count p s s) (by omega)
    have indexPure : index = position (identifier (view p s) (lookup s))
        (readNode (view p s) (node s)) (active p s s) := position_model p s
    have within : index ≤ count p s s := by
      rw [indexPure, ← active_length p s s]
      exact position_bound _ _ _
    obtain ⟨_, gated, gate, onward, gateBound, gateGranted⟩ := capacity_gate_granted entry next within
    rw [if_pos allowed] at onward
    obtain ⟨_, final, native, _, pc, _, _, _, nativeBound, nativeGranted⟩ :=
      success_path_granted entry checked onward.1 onward.2 within allowed
    refine ⟨_, final, ((setup.append scan).append gate).append native, pc, ?_, ?_⟩
    · simp only [List.length_append]
      have countBound := entry.countLimit
      change count p s s ≤ 16 at countBound
      omega
    · intro event included
      simp only [List.mem_append] at included
      rcases included with ((early | ordered) | gated) | last
      · exact setupGranted event early
      · exact scanGranted event ordered
      · exact gateGranted event gated
      · exact nativeGranted event last
  · obtain ⟨trace, final, run, pc, bound, _, granted⟩ :=
      reject_full_granted entry checked same fresh (Nat.le_of_not_gt allowed)
    exact ⟨trace, final, run, pc, by omega, granted⟩

end Discv5.CandidateInsert.RISCV64
