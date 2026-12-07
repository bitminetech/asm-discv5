import Proofs.Discv5CandidateInsertARM64Install

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (wordBytes write64_bytes)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)
open Discv5.Model.NodeCount.ARM64 (writeAt write_read)
open Discv5.Zero.ARM64 (Within)

def storeEvent (base : Address) (i : Site) (dest : Address) : Access := ⟨sitePC base i, none, some (dest, 8)⟩

theorem word_bytes_length (value : Address) : (wordBytes value).length = 8 := rfl

theorem store_at {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (source address : BitVec 5) (offset : Address) (data : DataFrame initial s.mem)
    (opcode : instructions[i.val]! = .str .X64 (.gpr source) (.Offset (.gpr address) offset))
    (listed : storeSite initial.pc (sitePC initial.pc i) = true)
    (following : BitVec.ofNat 64 (4*i.val) + 4#64 = BitVec.ofNat 64 (4*j.val))
    (writable : initial.mem.canWrite (s.readReg64 (.gpr address) + offset) 8 = true)
    (inside : ∀ p, Within (s.readReg64 (.gpr address) + offset) 8 p → (tableLoan initial).Contains p) :
    let a := s.readReg64 (.gpr address) + offset
    let t := (s.setMem (s.mem.write64 a (s.readReg64 (.gpr source)))).setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [storeEvent initial.pc i a] t ∧
      Cursor initial j t ∧ DataFrame initial t.mem := by
  let a := s.readReg64 (.gpr address) + offset
  let t := (s.setMem (s.mem.write64 a (s.readReg64 (.gpr source)))).setPC (sitePC initial.pc j)
  have permission : s.mem.canWrite a 8 = true := by
    unfold Memory.canWrite
    rw [data.allPerm]
    exact writable
  have effect : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [opcode]
    change (Discv5.ENREndpoint.ARM64.program initial.pc).evalInst
      (.str .X64 (.gpr source) (.Offset (.gpr address) offset)) s = t
    rw [Discv5.ENREndpoint.ARM64.store64 _ _ _ _ _ permission]
    change (s.setMem _).setPC (s.pc + 4#64) = t
    rw [cursor.here, site_add _ i j _ following]
  have step := retire_at entry i cursor.loaded cursor.live cursor.here effect
  have observed : observe initial.pc s instructions[i.val]! = storeEvent initial.pc i a := by
    rw [opcode]
    change (if storeSite initial.pc s.pc then Discv5.Bucket.ARM64.Access.mk s.pc none (some (a, 8))
      else Discv5.Bucket.ARM64.Access.mk s.pc none none) = _
    rw [cursor.here, if_pos listed]
    rfl
  rw [observed] at step
  have frame : DataFrame initial t.mem := by
    change DataFrame initial (s.mem.write64 a (s.readReg64 (.gpr source)))
    rw [write64_bytes]
    apply data.write
    intro p hit
    rw [word_bytes_length] at hit
    exact inside p hit
  exact ⟨step, ⟨frame.caller_image entry, rfl, cursor.live, cursor.io⟩, frame⟩

theorem status_in_slot (initial : State) (index : Nat) {p : Address}
    (hit : Within (slot initial index + 104#64) 8 p) : Within (slot initial index) 112 p := by
  obtain ⟨i, valid, rfl⟩ := hit
  refine ⟨104+i, by omega, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem status_write {initial : State} (entry : Entry initial) {index : Nat} (bound : index < capacity) :
    initial.mem.canWrite (slot initial index + 104#64) 8 = true := by
  unfold Memory.canWrite
  exact perm_subspan (slot_write entry bound (by decide : 112 ≤ 112)) (offset := 104) (by decide)

def clearTrace (initial : State) (index : Nat) : List Access :=
  [event initial.pc 55, storeEvent initial.pc 56 (slot initial index + 104#64)]

structure Cleared (initial current : State) : Prop where
  cursor : Cursor initial 57 current
  frame : DataFrame initial current.mem
  stack : current.sp = (Discv5.CandidateInsert.ARM64.frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial

theorem clear_status {initial s : State} {index : Nat} (entry : Entry initial) (placed : Placed initial s index)
    (bound : index < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s (clearTrace initial index) t ∧ Cleared initial t ∧
      t.mem = s.mem.write64 (slot initial index + 104#64) 0 := by
  let mid := writeAt s 9 0 (sitePC initial.pc 56)
  have first := placed.cursor.constant (j := 56) entry 9 0 (by decide) rfl rfl
  have at56 : Cursor initial 56 mid := first.2
  have address : mid.readReg64 (.gpr 23) = slot initial index := by simpa [mid, write_read] using placed.slotReg
  have destination : mid.readReg64 (.gpr 23) + 104#64 = slot initial index + 104#64 := congrArg (· + 104#64) address
  have permission : initial.mem.canWrite (mid.readReg64 (.gpr 23) + 104#64) 8 = true := by
    rw [destination]
    exact status_write entry bound
  have inside : ∀ p, Within (mid.readReg64 (.gpr 23) + 104#64) 8 p → (tableLoan initial).Contains p := by
    rw [destination]
    exact fun _ hit => slot_contains entry bound (by decide) (status_in_slot initial index hit)
  have second := store_at (j := 57) entry at56 9 23 104 placed.frame rfl (by simp [storeSite]) rfl permission inside
  let t := (mid.setMem (mid.mem.write64 (mid.readReg64 (.gpr 23) + 104#64)
    (mid.readReg64 (.gpr 9)))).setPC (sitePC initial.pc 57)
  have stable : Replay initial.pc (returnPC initial) mid
      [storeEvent initial.pc 56 (slot initial index + 104#64)] t := by
    rw [← destination]
    exact second.1
  refine ⟨t, first.1.append stable, ⟨second.2.1, second.2.2, placed.stack, ?_⟩, ?_⟩
  · change mid.readReg64 (.gpr 19) = _
    simpa [mid, write_read] using placed.lookupReg
  · change mid.mem.write64 (mid.readReg64 (.gpr 23) + 104#64) (mid.readReg64 (.gpr 9)) = _
    rw [destination]
    rfl

private theorem select_count {initial s : State} (entry : Entry initial) (cursor : Cursor initial 61 s) :
    let selected := if ConditionHolds .LS s.pstate then s.readReg64 (.gpr 9) else s.readReg64 (.gpr 10)
    let t := writeAt s 9 selected (sitePC initial.pc 62)
    Replay initial.pc (returnPC initial) s [event initial.pc 61] t ∧ Cursor initial 62 t := by
  apply cursor.write entry 9 _ none
  · change writeAt s 9 (if ConditionHolds .LS s.pstate then s.readReg64 (.gpr 9) else s.readReg64 (.gpr 10))
      (s.pc + 4#64) = _
    rw [cursor.here, site_add initial.pc 61 62 4#64 rfl]
  · exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) cursor.here

private theorem cmp_lower_same (x y : Address) : ConditionHolds .LS (compareFlags x y) = decide (x.toNat ≤ y.toNat) := by
  change (!((compareFlags x y).c && !(compareFlags x y).z)) = _
  rw [compare_carry, compare_zero]
  have exactEq : (x = y) ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm
  simp only [exactEq]
  by_cases equal : x.toNat = y.toNat
  · simp [equal]
  · by_cases lower : x.toNat ≤ y.toNat
    · have opposite : ¬y.toNat ≤ x.toNat := by omega
      simp [lower, opposite]
    · have opposite : y.toNat ≤ x.toNat := by omega
      simp [lower, opposite, equal]

def countUpdateTrace (initial : State) : List Access :=
  [event initial.pc 57 (some (countAddress initial, 8)), event initial.pc 58, event initial.pc 59,
    event initial.pc 60, event initial.pc 61, storeEvent initial.pc 62 (countAddress initial),
    event initial.pc 63, event initial.pc 64]

def nextCount (initial : State) : Address := BitVec.ofNat 64 (min (count initial + 1) capacity)

structure ReturnReady (initial current : State) (value : Address) : Prop where
  cursor : Cursor initial 66 current
  stack : current.sp = (frame initial).base
  resultReg : current.readReg64 .x0 = value

private theorem saturated (initial : State) (entry : Entry initial) :
    let updated := BitVec.ofNat 64 (count initial + 1)
    (if ConditionHolds .LS (compareFlags updated 16#64) then updated else 16#64) = nextCount initial := by
  have bound := entry.countLimit
  change count initial ≤ 16 at bound
  dsimp only
  rw [cmp_lower_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show count initial + 1 < 2^64 by omega)]
  change (if decide (count initial + 1 ≤ 16) then BitVec.ofNat 64 (count initial + 1) else 16#64) = _
  unfold nextCount
  change _ = BitVec.ofNat 64 (min (count initial + 1) 16)
  by_cases lower : count initial + 1 ≤ 16
  · simp [lower, Nat.min_eq_left lower]
  · have upper : 16 ≤ count initial + 1 := by omega
    simp [lower, Nat.min_eq_right upper]

def countSetupTrace (initial : State) : List Access :=
  [event initial.pc 57 (some (countAddress initial, 8)), event initial.pc 58, event initial.pc 59,
    event initial.pc 60, event initial.pc 61]

structure CountReady (initial before current : State) : Prop where
  cursor : Cursor initial 62 current
  stack : current.sp = (frame initial).base
  memory : current.mem = before.mem
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  countReg : current.readReg64 (.gpr 9) = nextCount initial

set_option maxHeartbeats 850000 in
theorem prepare_count {initial s : State} (entry : Entry initial) (ready : Cleared initial s)
    (oldCount : s.mem.read64 (countAddress initial) = initial.mem.read64 (countAddress initial)) :
    ∃ t, Replay initial.pc (returnPC initial) s (countSetupTrace initial) t ∧ CountReady initial s t := by
  have address : s.readReg64 (.gpr 19) + 48#64 = countAddress initial := by rw [ready.lookupReg]; rfl
  have permission : s.mem.canRead (s.readReg64 (.gpr 19) + 48#64) 8 = true := by
    rw [address]
    apply ready.frame.readable
    exact read_subspan entry.lookupRead (offset := 48) (width := 8) (by change 48 + 8 ≤ 1848; decide)
  let t58 := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 19) + 48#64)) (sitePC initial.pc 58)
  let t59 := writeAt t58 9 (t58.readReg64 (.gpr 9) + 1#64) (sitePC initial.pc 59)
  let t60 := writeAt t59 10 16 (sitePC initial.pc 60)
  let flags := compareFlags (t60.readReg64 (.gpr 9)) (t60.readReg64 (.gpr 10))
  let t61 := (t60.setPState flags).setPC (sitePC initial.pc 61)
  let chosen := if ConditionHolds .LS t61.pstate then t61.readReg64 (.gpr 9) else t61.readReg64 (.gpr 10)
  let t62 := writeAt t61 9 chosen (sitePC initial.pc 62)
  have load := ready.cursor.load64 (j := 58) entry 9 19 48 (by decide) rfl rfl permission
  have at58 : Cursor initial 58 t58 := load.2
  have add := at58.add (j := 59) entry 9 9 1 (by decide) rfl rfl
  have at59 : Cursor initial 59 t59 := add.2
  have limit := at59.constant (j := 60) entry 10 16 (by decide) rfl rfl
  have at60 : Cursor initial 60 t60 := limit.2
  have compare := at60.compare (j := 61) entry 9 10 rfl rfl
  have at61 : Cursor initial 61 t61 := compare.2
  have select := select_count entry at61
  have width : t60.readReg64 (.gpr 10) = 16#64 := rfl
  have addition : t60.readReg64 (.gpr 9) = BitVec.ofNat 64 (count initial + 1) := by
    simp [t60, t59, t58, write_read]
    have readAddress : s.readReg64 (.gpr 19#5) + 48#64 = countAddress initial := address
    rw [readAddress, oldCount, BitVec.ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (initial.mem.read64 (countAddress initial)).isLt).symm
  have chosenValue : chosen = nextCount initial := by
    change (if ConditionHolds .LS (compareFlags (t60.readReg64 (.gpr 9)) (t60.readReg64 (.gpr 10))) then
      t60.readReg64 (.gpr 9) else t60.readReg64 (.gpr 10)) = _
    rw [addition, width]
    exact saturated initial entry
  have loadTrace : Replay initial.pc (returnPC initial) s
      [event initial.pc 57 (some (countAddress initial, 8))] t58 := by
    rw [← address]
    exact load.1
  refine ⟨t62, loadTrace.append (add.1.append (limit.1.append (compare.1.append select.1))),
    ⟨select.2, ready.stack, rfl, ?_, chosenValue⟩⟩
  change (writeAt t60 9 chosen (sitePC initial.pc 62)).readReg64 (.gpr 19) = _
  simpa [t60, t59, t58, write_read] using ready.lookupReg

theorem update_count {initial s : State} (entry : Entry initial) (ready : Cleared initial s)
    (oldCount : s.mem.read64 (countAddress initial) = initial.mem.read64 (countAddress initial)) :
    ∃ t, Replay initial.pc (returnPC initial) s (countUpdateTrace initial) t ∧
      ReturnReady initial t 1 ∧ DataFrame initial t.mem ∧
      t.mem = s.mem.write64 (countAddress initial) (nextCount initial) := by
  obtain ⟨u, steps, setup⟩ := prepare_count entry ready oldCount
  have destination : u.readReg64 (.gpr 19) + 48#64 = countAddress initial := by rw [setup.lookupReg]; rfl
  have writable : initial.mem.canWrite (u.readReg64 (.gpr 19) + 48#64) 8 = true := by
    rw [destination]
    have grant := perm_subspan entry.tableWrite (offset := 0) (width := 8) (by change 8 ≤ 1800; decide)
    have zero : BitVec.ofNat 64 0 = 0#64 := rfl
    simpa only [tableLoan, zero, BitVec.add_zero] using grant
  have inside : ∀ p, Within (u.readReg64 (.gpr 19) + 48#64) 8 p → (tableLoan initial).Contains p := by
    rw [destination]
    exact fun _ => count_contains entry
  have store := store_at (j := 63) entry setup.cursor 9 19 48 (setup.memory.symm ▸ ready.frame) rfl
    (by simp [storeSite]) rfl writable inside
  let t63 := (u.setMem (u.mem.write64 (u.readReg64 (.gpr 19) + 48#64) (u.readReg64 (.gpr 9)))).setPC
    (sitePC initial.pc 63)
  let t64 := writeAt t63 0 1 (sitePC initial.pc 64)
  have at63 : Cursor initial 63 t63 := store.2.1
  have retValue := at63.constant (j := 64) entry 0 1 (by decide) rfl rfl
  have at64 : Cursor initial 64 t64 := retValue.2
  have branch := at64.jump (j := 66) entry 8 rfl rfl
  have storeTrace : Replay initial.pc (returnPC initial) u [storeEvent initial.pc 62 (countAddress initial)] t63 := by
    rw [← destination]
    exact store.1
  refine ⟨_, steps.append (storeTrace.append (retValue.1.append branch.1)),
    ⟨branch.2, setup.stack, rfl⟩, store.2.2, ?_⟩
  change u.mem.write64 (u.readReg64 (.gpr 19) + 48#64) (u.readReg64 (.gpr 9)) = _
  rw [setup.memory, destination, setup.countReg]

theorem reject_value {initial s : State} (entry : Entry initial) (cursor : Cursor initial 65 s)
    (stack : s.sp = (frame initial).base) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 65] t ∧
      ReturnReady initial t 0 ∧ t.mem = s.mem := by
  have step := cursor.constant (j := 66) entry 0 0 (by decide) rfl rfl
  exact ⟨_, step.1, ⟨step.2, stack, rfl⟩, rfl⟩

end Discv5.CandidateInsert.ARM64
