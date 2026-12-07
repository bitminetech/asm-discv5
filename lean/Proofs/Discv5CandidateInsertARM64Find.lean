import Proofs.Discv5CandidateInsertARM64Compare
import Proofs.Discv5CandidateInsertARM64Table
import Proofs.Discv5CandidateFindARM64Boundary

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.Model.NodeCount.ARM64 (writeAt write_read write_mem write_same write_other)

structure FindReady (initial current : State) : Prop where
  cursor : Cursor initial 18 current
  memory : current.mem = spilled initial
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  left : current.readReg64 .x0 = lookup initial
  right : current.readReg64 .x1 = node initial

theorem reject_local {initial s checked : State} (entry : Entry initial) (comparison : Compared initial s checked)
    (localNode : checked.readReg64 .x0 ≠ 0#64) :
    let t := checked.setPC (sitePC initial.pc 65)
    Replay initial.pc (returnPC initial) checked [event initial.pc 15] t ∧ Cursor initial 65 t := by
  have branch : (!(checked.readReg64 .x0 == 0#64)) = true := by simp [localNode]
  exact comparison.cursor.cbnz entry 200 true rfl branch rfl

theorem prepare_find {initial s checked : State} (entry : Entry initial) (prepared : Prepared initial s)
    (comparison : Compared initial s checked) (nonlocal : checked.readReg64 .x0 = 0) :
    ∃ t, Replay initial.pc (returnPC initial) checked [event initial.pc 15, event initial.pc 16,
      event initial.pc 17] t ∧ FindReady initial t := by
  let t16 := checked.setPC (sitePC initial.pc 16)
  let t17 := writeAt t16 0 (t16.readReg64 (.gpr 19)) (sitePC initial.pc 17)
  let t18 := writeAt t17 1 (t17.readReg64 (.gpr 20)) (sitePC initial.pc 18)
  have resultZero : (!(checked.readReg64 .x0 == 0#64)) = false := by simp [nonlocal]
  have fall := comparison.cursor.cbnz (j := 16) entry 200 false rfl resultZero rfl
  have cursor16 : Cursor initial 16 t16 := fall.2
  have lookupMove := cursor16.move (j := 17) entry 0 19 (by decide) rfl rfl
  have cursor17 : Cursor initial 17 t17 := lookupMove.2
  have nodeMove := cursor17.move (j := 18) entry 1 20 (by decide) rfl rfl
  have lookupValue : t16.readReg64 (.gpr 19) = lookup initial :=
    (comparison.kept 19 (by decide) (by decide)).trans prepared.lookupReg
  have nodeValue : t16.readReg64 (.gpr 20) = node initial :=
    (comparison.kept 20 (by decide) (by decide)).trans prepared.nodeReg
  refine ⟨t18, fall.1.append (lookupMove.1.append nodeMove.1), ⟨nodeMove.2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [t18, t17, write_mem] using comparison.memory
  · exact comparison.stack
  · simpa [t18, t17, write_read] using lookupValue
  · simpa [t18, t17, write_read] using nodeValue
  · simpa [t18, t17, write_read] using lookupValue
  · simpa [t18, t17, write_read] using nodeValue

def findEnter (initial current : State) : State :=
  writeAt current 30 (sitePC initial.pc 19) (findAddress initial.pc)

theorem invoke_find {initial s : State} (entry : Entry initial) (ready : FindReady initial s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 18] (findEnter initial s) := by
  have effect : (program initial.pc).evalInst instructions[18]! s = findEnter initial s := by
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-296#64))) = _
    rw [ready.cursor.here, site_add initial.pc 18 19 4#64 rfl, (linked_targets initial.pc).2.1]
    rfl
  have stepped := retire_at entry 18 ready.cursor.loaded ready.cursor.live ready.cursor.here effect
  have observed : observe initial.pc s instructions[(18 : Site).val]! = event initial.pc 18 := by
    change Discv5.Bucket.ARM64.Access.mk s.pc none none = _
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.cursor.here
  rwa [observed] at stepped

theorem find_equal_pc (base : Address) : Discv5.CandidateFind.ARM64.target (findAddress base) = equalAddress base := by
  simp only [Discv5.CandidateFind.ARM64.target, findAddress, equalAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem nested_base (s : State) : (frame s).base - 96#64 = (nestedFrame s).base := by
  simp only [frame, nestedFrame, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem find_arguments {initial s : State} (ready : FindReady initial s) :
    Discv5.CandidateFind.ARM64.lookup (findEnter initial s) = lookup initial ∧
      Discv5.CandidateFind.ARM64.needle (findEnter initial s) = node initial := by
  exact ⟨(write_other s 30 0 _ _ (by decide)).trans ready.left,
    (write_other s 30 1 _ _ (by decide)).trans ready.right⟩

theorem find_stack {initial s : State} (ready : FindReady initial s) :
    Discv5.CandidateFind.ARM64.stack (findEnter initial s) = nestedFrame initial := by
  change Region.mk (s.sp - 96#64) 96 = nestedFrame initial
  rw [ready.stack, nested_base]
  rfl

def findCode (base : Address) : Region := ⟨findAddress base, 132⟩
def findEqualCode (base : Address) : Region := ⟨equalAddress base, 44⟩

private theorem find_code (base : Address) : findCode base ∈ code base := by simp [code, findCode]
private theorem equal_code (base : Address) : findEqualCode base ∈ code base := by simp [code, findEqualCode]

private theorem find_address_nat {s : State} (entry : Entry s) :
    (findAddress s.pc).toNat = s.pc.toNat - 224 := by
  unfold findAddress
  apply BitVec.toNat_sub_of_le
  change 224 ≤ s.pc.toNat
  have := entry.codeBelow
  omega

private theorem equal_address_nat {s : State} (entry : Entry s) :
    (equalAddress s.pc).toNat = s.pc.toNat - 11680 := by
  unfold equalAddress
  apply BitVec.toNat_sub_of_le
  change 11680 ≤ s.pc.toNat
  have := entry.codeBelow
  omega

private theorem equal_before_find {s : State} (entry : Entry s) : (findEqualCode s.pc).Disjoint (findCode s.pc) := by
  intro p inEqual inFind
  change (equalAddress s.pc).toNat ≤ p.toNat ∧ p.toNat < (equalAddress s.pc).toNat + 44 at inEqual
  change (findAddress s.pc).toNat ≤ p.toNat ∧ p.toNat < (findAddress s.pc).toNat + 132 at inFind
  rw [equal_address_nat entry] at inEqual
  rw [find_address_nat entry] at inFind
  have := entry.codeBelow
  omega

private theorem find_before_caller {s : State} (entry : Entry s) : (findCode s.pc).Disjoint (callerCode s.pc) := by
  intro p inFind inCaller
  change (findAddress s.pc).toNat ≤ p.toNat ∧ p.toNat < (findAddress s.pc).toNat + 132 at inFind
  change s.pc.toNat ≤ p.toNat ∧ p.toNat < s.pc.toNat + 292 at inCaller
  rw [find_address_nat entry] at inFind
  have := entry.codeBelow
  omega

private theorem equal_before_caller {s : State} (entry : Entry s) : (findEqualCode s.pc).Disjoint (callerCode s.pc) := by
  intro p inEqual inCaller
  change (equalAddress s.pc).toNat ≤ p.toNat ∧ p.toNat < (equalAddress s.pc).toNat + 44 at inEqual
  change s.pc.toNat ≤ p.toNat ∧ p.toNat < s.pc.toNat + 292 at inCaller
  rw [equal_address_nat entry] at inEqual
  have := entry.codeBelow
  omega

private theorem find_image_after_spills {s : State} (entry : Entry s) :
    Discv5.CandidateFind.ARM64.ImageLoaded (findAddress s.pc) (spilled s) := by
  intro i
  obtain ⟨aligned, executable, encoded⟩ := entry.findImage i
  refine ⟨aligned, ?_, ?_⟩
  · unfold spilled Memory.canExec
    rwa [writeBytes_allPerm]
  · have same := code_after_spills entry (saved := savedBytes s 6) (by rw [saved_length]; decide)
      (find_code s.pc) (i := i.val) (by have := i.isLt; change 4 * i.val + 4 ≤ 132; omega)
    exact same.trans encoded

theorem after_spills_count {s : State} (entry : Entry s) : (spilled s).read64 (countAddress s) =
    s.mem.read64 (countAddress s) := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i hi
  apply frame_write_outside entry (by rw [saved_length]; decide)
  apply entry.stackLookup
  change (lookupLoan s).Contains (lookup s + BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.lookupValid (show 48 + i < 1848 by omega)

set_option maxHeartbeats 900000 in
theorem find_ready_entry {initial s : State} (entry : Entry initial) (ready : FindReady initial s) :
    Discv5.CandidateFind.ARM64.Entry (findEnter initial s) := by
  let entered := findEnter initial s
  obtain ⟨lookupValue, nodeValue⟩ := find_arguments ready
  have nested := find_stack ready
  have mem : entered.mem = spilled initial := ready.memory
  have pc : entered.pc = findAddress initial.pc := rfl
  have lr : Discv5.CandidateFind.ARM64.returnPC entered = sitePC initial.pc 19 := write_same s 30 _ _ (by decide)
  have table : Discv5.CandidateFind.ARM64.tableLoan entered = lookupLoan initial := by
    unfold Discv5.CandidateFind.ARM64.tableLoan lookupLoan
    rw [lookupValue]
  have codeRange : Discv5.CandidateFind.ARM64.callerCode entered = findCode initial.pc := rfl
  have equalRange : Discv5.CandidateFind.ARM64.calleeCode entered = findEqualCode initial.pc := by
    unfold Discv5.CandidateFind.ARM64.calleeCode findEqualCode
    rw [pc, find_equal_pc]
  have needleRegion : Discv5.CandidateFind.ARM64.needleLoan entered = ⟨node initial, 32⟩ := by
    change (Region.mk (Discv5.CandidateFind.ARM64.needle (findEnter initial s)) 32) = _
    rw [nodeValue]
  have countValue : Discv5.CandidateFind.ARM64.count entered = count initial := by
    unfold Discv5.CandidateFind.ARM64.count Discv5.CandidateFind.ARM64.countAddress
    rw [lookupValue, mem]
    exact congrArg BitVec.toNat (after_spills_count entry)
  refine {
    running := ready.cursor.live
    callerImage := ?_
    calleeImage := ?_
    callerValid := ?_
    calleeValid := ?_
    calleeBelow := ?_
    separateCode := ?_
    stackLower := ?_
    stackAligned := ?_
    stackRead := ?_
    stackWrite := ?_
    needleValid := ?_
    tableValid := ?_
    countLimit := ?_
    countRead := ?_
    needleRead := ?_
    candidateRead := ?_
    stackCaller := ?_
    stackCallee := ?_
    stackNeedle := ?_
    stackTable := ?_
    returnOutside := ?_
    returnAligned := ?_
    returnExecutable := ?_ }
  · rw [pc, mem]
    exact find_image_after_spills entry
  · rw [pc, mem, find_equal_pc]
    exact equal_image_after_spills entry
  · rw [codeRange]
    exact entry.codeValid _ (find_code initial.pc)
  · rw [equalRange]
    exact entry.codeValid _ (equal_code initial.pc)
  · rw [pc, find_address_nat entry]
    have := entry.codeBelow
    omega
  · rw [codeRange, equalRange]
    exact equal_before_find entry
  · change 96 ≤ s.sp.toNat
    rw [ready.stack, frame_base_nat entry]
    have := entry.stackLower
    omega
  · change s.sp.toNat % 16 = 0
    rw [ready.stack, frame_base_nat entry]
    have := entry.stackLower
    have := entry.stackAligned
    omega
  · intro i hi
    rw [nested, mem]
    exact nested_read_after_spills entry hi
  · rw [nested, mem]
    exact nested_write_after_spills entry
  · rw [needleRegion]
    exact node_id_valid entry
  · rw [table]
    exact entry.lookupValid
  · rw [countValue]
    exact entry.countLimit
  · unfold Discv5.CandidateFind.ARM64.countAddress
    rw [lookupValue, mem]
    exact count_read_after_spills entry
  · have loan := read_after_spills entry (saved := savedBytes initial 6) (by rw [saved_length]; decide)
      entry.nodeValid (entry.writableSeparate _ (by simp [nodeLoan])).1 entry.nodeRead
    rw [nodeValue, mem]
    intro i hi
    exact read_subspan loan (by change i + 1 ≤ 104; omega)
  · intro i included
    rw [countValue] at included
    rw [lookupValue, mem]
    have loan := slot_read_after_spills entry (Nat.lt_of_lt_of_le included entry.countLimit)
    intro j hj
    exact read_subspan loan (by change j + 1 ≤ 112; omega)
  · rw [codeRange, nested]
    exact fun a found inNested => (entry.writableSeparate _ (List.mem_append_left _ (find_code initial.pc))).1
      a found (nested_within_stack inNested)
  · rw [equalRange, nested]
    exact fun a found inNested => (entry.writableSeparate _ (List.mem_append_left _ (equal_code initial.pc))).1
      a found (nested_within_stack inNested)
  · rw [needleRegion, nested]
    intro a found inNested
    apply (entry.writableSeparate (nodeLoan initial) (by simp)).1 a _ (nested_within_stack inNested)
    change (node initial).toNat ≤ a.toNat ∧ a.toNat < (node initial).toNat + 104
    change (node initial).toNat ≤ a.toNat ∧ a.toNat < (node initial).toNat + 32 at found
    omega
  · rw [table, nested]
    exact fun a found inNested => entry.stackLookup a found (nested_within_stack inNested)
  · rw [lr, codeRange, equalRange]
    have returnInCaller := offset_in (caller_valid entry) (show 76 < (callerCode initial.pc).size by
      change 76 < 292
      decide)
    exact ⟨fun found => find_before_caller entry _ found returnInCaller,
      fun found => equal_before_caller entry _ found returnInCaller⟩
  · rw [lr]
    exact (ready.cursor.loaded 19).1
  · rw [lr]
    exact (ready.cursor.loaded 19).2.1

private theorem find_store_site_false {s : State} (entry : Entry s) {p : Address}
    (inCallee : (findCode s.pc).Contains p ∨ (findEqualCode s.pc).Contains p) : storeSite s.pc p = false := by
  have copyBefore (off : Nat) (short : off ≤ 32) :
      (copyAddress s.pc + BitVec.ofNat 64 off).toNat < p.toNat := by
    have b := entry.codeBelow
    have raw : (copyAddress s.pc).toNat = s.pc.toNat - 11776 := by
      unfold copyAddress
      exact BitVec.toNat_sub_of_le b
    have address := s.pc.isLt
    have position : (copyAddress s.pc + BitVec.ofNat 64 off).toNat = (copyAddress s.pc).toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [position, raw]
    rcases inCallee with inside | inside
    · have low : (findAddress s.pc).toNat ≤ p.toNat := inside.1
      rw [find_address_nat entry] at low
      omega
    · have low : (equalAddress s.pc).toNat ≤ p.toNat := inside.1
      rw [equal_address_nat entry] at low
      omega
  have outside : ¬(callerCode s.pc).Contains p := by
    rcases inCallee with inside | inside
    · exact find_before_caller entry _ inside
    · exact equal_before_caller entry _ inside
  have different (i : Site) : p ≠ sitePC s.pc i := by
    intro same
    apply outside
    rw [same]
    exact offset_in (caller_valid entry) (by change 4 * i.val < 292; have := i.isLt; omega)
  have copyFirst : p ≠ copyAddress s.pc + 12#64 := by
    intro same
    have order := copyBefore 12 (by decide)
    exact (Nat.ne_of_gt order) (congrArg BitVec.toNat same)
  have copySecond : p ≠ copyAddress s.pc + 32#64 := by
    intro same
    have order := copyBefore 32 (by decide)
    exact (Nat.ne_of_gt order) (congrArg BitVec.toNat same)
  simp only [storeSite, beq_eq_false_iff_ne.mpr (different 56), beq_eq_false_iff_ne.mpr (different 62),
    beq_eq_false_iff_ne.mpr copyFirst, beq_eq_false_iff_ne.mpr copySecond, Bool.or_false]

private theorem find_observe {initial s : State} (entry : Entry initial) (instruction : Instr)
    (inside : (findCode initial.pc).Contains s.pc ∨ (findEqualCode initial.pc).Contains s.pc) :
    observe initial.pc s instruction = Discv5.CandidateFind.ARM64.observe s instruction := by
  cases instruction <;> try rfl
  case str size rt mode =>
    have notStore := find_store_site_false entry inside
    cases size <;> simp [observe, notStore, Discv5.CandidateFind.ARM64.observe, Discv5.Bucket.ARM64.observe]

private theorem find_event_pc (s : State) (i : Instr) : (Discv5.CandidateFind.ARM64.observe s i).pc = s.pc := by
  unfold Discv5.CandidateFind.ARM64.observe
  split
  · rfl
  · unfold Discv5.Bucket.ARM64.observe
    split <;> rfl

private theorem inline_find {initial start final : State} {stop : Address} {events : List Access}
    (entry : Entry initial) (native : Discv5.CandidateFind.ARM64.Replay (findAddress initial.pc) stop start events final)
    (permit : ∀ e ∈ events, (findCode initial.pc).Contains e.pc ∨ (findEqualCode initial.pc).Contains e.pc) :
    Replay initial.pc (returnPC initial) start events final := by
  induction native with
  | done => exact .done _
  | @next s t i tail live _ fetched _ ih =>
    have inCallee : (findCode initial.pc).Contains s.pc ∨ (findEqualCode initial.pc).Contains s.pc := by
      have hit := permit (Discv5.CandidateFind.ARM64.observe s i) (by simp)
      rwa [find_event_pc] at hit
    have notReturn : s.pc ≠ returnPC initial := by
      intro eq
      have outside := (entry.returnOutside 0 (by decide)).1
      rcases inCallee with find | equal
      · exact outside (findCode initial.pc) (find_code initial.pc) (by simpa [← eq] using find)
      · exact outside (findEqualCode initial.pc) (equal_code initial.pc) (by simpa [← eq] using equal)
    have rest := ih (fun e present => permit e (List.mem_cons_of_mem _ present))
    rw [← find_observe entry i inCallee]
    exact .next live notReturn fetched rest

abbrev CheckedFind := Discv5.Baseline.Equal Discv5.CandidateFind.ARM64.requirements

structure FindReturned (initial before after : State) : Prop where
  cursor : Cursor initial 19 after
  stack : after.sp = (frame initial).base
  memory : after.mem = Discv5.CandidateFind.ARM64.spilled (findEnter initial before)
  lookupReg : after.readReg64 (.gpr 19) = lookup initial
  nodeReg : after.readReg64 (.gpr 20) = node initial
  value : Discv5.CandidateFind.ARM64.Returned (findEnter initial before) after
  outerFrame : ∀ p, ¬(nestedFrame initial).Contains p → after.mem.cells p = (spilled initial).cells p
  permissions : after.mem.perm = (spilled initial).perm

def findTrace (initial current : State) : List Access :=
  event initial.pc 18 :: Discv5.CandidateFind.ARM64.wholeTrace (findEnter initial current)

private theorem resume_image {initial before after : State} (entry : Entry initial)
    (ready : FindReady initial before)
    (outer : ∀ p, ¬(nestedFrame initial).Contains p → after.mem.cells p = (spilled initial).cells p) :
    ImageLoaded initial.pc after.mem := by
  intro i
  obtain ⟨align, exec, word⟩ := ready.cursor.loaded i
  rw [ready.memory] at exec word
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rw [Discv5.ENREndpoint.ARM64.allPerm_same _ _ _]
    · exact exec
    · intro k hk
      apply outer
      intro hit
      have current : (callerCode initial.pc).Contains (sitePC initial.pc i + BitVec.ofNat 64 k) := by
        rw [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in (caller_valid entry) (by change 4 * i.val + k < 292; have := i.isLt; omega)
      exact (entry.writableSeparate _ (List.mem_append_left _ (caller_in_code initial.pc))).1 _ current
        (nested_within_stack hit)
  · apply Eq.trans (Discv5.Bucket.ARM64.read32_agrees (before := spilled initial) ?_) word
    intro k hk
    apply outer
    intro hit
    have current : (callerCode initial.pc).Contains (sitePC initial.pc i + BitVec.ofNat 64 k) := by
      rw [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in (caller_valid entry) (by change 4 * i.val + k < 292; have := i.isLt; omega)
    exact (entry.writableSeparate _ (List.mem_append_left _ (caller_in_code initial.pc))).1 _ current
      (nested_within_stack hit)

set_option maxHeartbeats 900000 in
theorem call_find {initial s : State} (compare : Discv5.CandidateFind.ARM64.CheckedCompare)
    (callee : CheckedFind) (entry : Entry initial) (ready : FindReady initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s (findTrace initial s) t ∧ FindReturned initial s t := by
  let entered := findEnter initial s
  have call := find_ready_entry entry ready
  obtain ⟨t, run, restored, _⟩ := Discv5.CandidateFind.ARM64.run_call compare call
  have done : Discv5.CandidateFind.ARM64.Completed entered t _ := ⟨run, restored.returnPC⟩
  have used := callee.memorySafety entered t _ call done
  have codeOne : Discv5.CandidateFind.ARM64.callerCode entered = findCode initial.pc := rfl
  have codeTwo : Discv5.CandidateFind.ARM64.calleeCode entered = findEqualCode initial.pc := by
    unfold Discv5.CandidateFind.ARM64.calleeCode findEqualCode
    change Region.mk (Discv5.CandidateFind.ARM64.target (findAddress initial.pc)) 44 = _
    rw [find_equal_pc]
  have allowed : ∀ ev ∈ Discv5.CandidateFind.ARM64.wholeTrace entered,
      (findCode initial.pc).Contains ev.pc ∨ (findEqualCode initial.pc).Contains ev.pc := by
    intro ev listed
    rcases (used.1 ev listed).2.1 with left | right
    · have found := left 0 (by decide)
      rw [codeOne] at found
      exact Or.inl (by simpa using found)
    · have found := right 0 (by decide)
      rw [codeTwo] at found
      exact Or.inr (by simpa using found)
  have outside : ∀ p, ¬(nestedFrame initial).Contains p → t.mem.cells p = (spilled initial).cells p := by
    intro p nonhit
    have nested := find_stack ready
    rw [← nested] at nonhit
    exact (used.2.1 p nonhit).trans (congrArg (fun m : Memory => m.cells p) ready.memory)
  have perms : t.mem.perm = (spilled initial).perm := by
    funext p
    exact (used.2.2 p).trans (congrArg (fun m : Memory => m.perm p) ready.memory)
  have returned := callee.abi entered t _ call done
  have traceKept := congrArg State.trace restored.preserved.ambient
  have oracleKept := congrArg State.oracleIdx restored.preserved.ambient
  have io : IOFrame initial t := ready.cursor.io.trans (t := entered) ⟨traceKept, oracleKept⟩
  have link : Discv5.CandidateFind.ARM64.returnPC entered = sitePC initial.pc 19 := write_same s 30 _ _ (by decide)
  refine ⟨t, (invoke_find entry ready).append (inline_find entry run allowed),
    ⟨⟨resume_image entry ready outside, returned.1.trans link, returned.2.2.1, io⟩,
      returned.2.1.trans ready.stack, restored.memory, ?_, ?_, callee.reference entered t _ call done,
      outside, perms⟩⟩
  · exact (restored.registers 19 (by decide) (by decide)).trans
      ((write_other s 30 19 _ _ (by decide)).trans ready.lookupReg)
  · exact (restored.registers 20 (by decide) (by decide)).trans
      ((write_other s 30 20 _ _ (by decide)).trans ready.nodeReg)

theorem cells_after_find {initial before after : State} (entry : Entry initial)
    (run : FindReturned initial before after) {p : Address} (outside : ¬(stack initial).Contains p) :
    after.mem.cells p = initial.mem.cells p :=
  (run.outerFrame p (fun hit => outside (nested_within_stack hit))).trans
    (frame_write_outside entry (by rw [saved_length]; decide) outside)

theorem read_after_find {initial before after : State} (entry : Entry initial)
    (run : FindReturned initial before after) {region : Region}
    (valid : region.Valid) (apart : region.Disjoint (stack initial))
    (readable : initial.mem.canRead region.base region.size = true) :
    after.mem.canRead region.base region.size = true := by
  apply Eq.trans (Discv5.ENREndpoint.ARM64.canRead_same _ _ ?_) readable
  intro j hj
  exact cells_after_find entry run (apart _ (offset_in valid hj))

theorem code_after_find {initial before after : State} (entry : Entry initial)
    (run : FindReturned initial before after) {region : Region} (linked : region ∈ code initial.pc)
    {i : Nat} (fits : 4 * i + 4 ≤ region.size) :
    let a := region.base + BitVec.ofNat 64 (4 * i)
    after.mem.canExec a 4 = initial.mem.canExec a 4 ∧ after.mem.read32 a = initial.mem.read32 a := by
  let a := region.base + BitVec.ofNat 64 (4 * i)
  have same (j : Nat) (hj : j < 4) : after.mem.cells (a + BitVec.ofNat 64 j) =
      initial.mem.cells (a + BitVec.ofNat 64 j) := by
    apply cells_after_find entry run (p := a + BitVec.ofNat 64 j)
    apply (entry.writableSeparate _ (List.mem_append_left _ linked)).1
    change region.Contains (region.base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.codeValid _ linked) (by omega)
  exact ⟨Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same, Discv5.Bucket.ARM64.read32_agrees same⟩

end Discv5.CandidateInsert.ARM64
