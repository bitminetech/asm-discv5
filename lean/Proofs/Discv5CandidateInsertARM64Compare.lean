import Proofs.Discv5CandidateInsertARM64Prepare
import Proofs.Discv5CandidateInsertARM64Identifier
import Proofs.Discv5ByteEqualARM64Replay
import Requirements.Discv5ByteEqualARM64

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

private abbrev EqualEntry := Discv5.Requirements.ByteEqual.ARM64.Entry
private abbrev EqualObservation := Discv5.Model.ByteEqual.ARM64.Observation

private def equalCode (base : Address) : Region := ⟨equalAddress base, 44⟩

private theorem equal_code (base : Address) : equalCode base ∈ code base := by simp [code, equalCode]

private theorem code_distinct {s : State} (entry : Entry s) : (equalCode s.pc).Disjoint (callerCode s.pc) := by
  intro p equalHit callerHit
  have low := entry.codeBelow
  change (s.pc - 11680#64).toNat ≤ p.toNat ∧ p.toNat < (s.pc - 11680#64).toNat + 44 at equalHit
  change s.pc.toNat ≤ p.toNat ∧ p.toNat < s.pc.toNat + 292 at callerHit
  rw [BitVec.toNat_sub_of_le (show (11680#64).toNat ≤ s.pc.toNat by change 11680 ≤ _; omega)] at equalHit
  change _ ∧ p.toNat < s.pc.toNat - 11680 + 44 at equalHit
  omega

theorem node_id_valid {s : State} (entry : Entry s) : (Region.mk (node s) 32).Valid := by
  have extent := entry.nodeValid
  change (node s).toNat + 104 ≤ 2^64 at extent
  change (node s).toNat + 32 ≤ 2^64
  omega

theorem local_id_valid {s : State} (entry : Entry s) : (localLoan s).Valid := by
  have extent := entry.localValid
  change ((statePtr s) + 72#64).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((statePtr s).toNat + 72) % 2^64 + 32 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem equal_image_after_spills {s : State} (entry : Entry s) :
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (equalAddress s.pc) (spilled s) := by
  intro i hi
  obtain ⟨aligned, executable, encoded⟩ := entry.equalImage i hi
  refine ⟨aligned, ?_, ?_⟩
  · unfold spilled Memory.canExec
    rwa [writeBytes_allPerm]
  · have same := code_after_spills entry (saved := savedBytes s 6) (by rw [saved_length]; decide)
      (equal_code s.pc) (i := i) (by change i < 11 at hi; change 4 * i + 4 ≤ 44; omega)
    exact same.trans encoded

def mapEqual (e : Discv5.Model.ByteEqual.ARM64.Observation) : Access := ⟨e.1, e.2.map (fun a => (a, 1)), none⟩

private theorem equal_compatible (base : Address) (s : State) (i : Fin 11) :
    let op := Discv5.Model.ByteEqual.ARM64.instructions[i.val]!
    (program base).evalInst op s = (Discv5.Model.ByteEqual.ARM64.program (equalAddress base)).evalInst op s ∧
      observe base s op = mapEqual (Discv5.Model.ByteEqual.ARM64.observe op s) := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  dsimp
  rcases sites with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩

private theorem inline_equal {initial s t : State} {trace : List EqualObservation} (entry : Entry initial)
    (callee : Discv5.Model.ByteEqual.ARM64.Replay (equalAddress initial.pc) s trace t) :
    Replay initial.pc (returnPC initial) s (trace.map mapEqual) t := by
  induction callee with
  | done => exact .done _
  | @next before after tail i atPC live fetched _ ih =>
    have within : (equalCode initial.pc).Contains before.pc := by
      rw [atPC]
      exact offset_in (entry.codeValid _ (equal_code initial.pc)) (by
        have := i.isLt
        change 4 * i.val < 44
        omega)
    have different : before.pc ≠ returnPC initial := by
      intro same
      apply (entry.returnOutside 0 (by decide)).1 _ (equal_code initial.pc)
      simpa only [← same, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using within
    have compatible := equal_compatible initial.pc before i
    simp only [List.map_cons, ← compatible.2]
    exact .next live different fetched (compatible.1.symm ▸ ih)

def localCheckEvents (s : State) : List Access := event s.pc 14 ::
  (Discv5.Model.ByteEqual.ARM64.callTrace (equalAddress s.pc) (localId s) (node s) 32).map mapEqual

structure Compared (initial before after : State) : Prop where
  cursor : Cursor initial 15 after
  memory : after.mem = spilled initial
  stack : after.sp = (frame initial).base
  result : after.readReg64 .x0 = Discv5.Reference.byteEqual
    (fun i => (spilled initial).read8 (localId initial + BitVec.ofNat 64 i))
    (fun i => (spilled initial).read8 (node initial + BitVec.ofNat 64 i)) 32
  kept : ∀ r : BitVec 5, 6 ≤ r.toNat → r.toNat < 30 → after.readReg64 (.gpr r) = before.readReg64 (.gpr r)

def callState (initial current : State) : State :=
  writeAt current 30 (sitePC initial.pc 15) (equalAddress initial.pc)

private theorem invoke_local_compare {initial s : State} (entry : Entry initial) (ready : Prepared initial s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 14] (callState initial s) := by
  have exactBranch : (program initial.pc).evalInst instructions[14]! s = callState initial s := by
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-11736#64))) = _
    rw [ready.cursor.here, site_add initial.pc 14 15 4#64 rfl, (linked_targets initial.pc).1]
    rfl
  have invoke := retire_at entry 14 ready.cursor.loaded ready.cursor.live ready.cursor.here exactBranch
  have observed : observe initial.pc s instructions[(14 : Site).val]! = event initial.pc 14 := by
    change Discv5.Bucket.ARM64.Access.mk s.pc none none = _
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.cursor.here
  rwa [observed] at invoke

theorem compare_entry {initial s : State} (entry : Entry initial) (ready : Prepared initial s) :
    EqualEntry (callState initial s) := by
  let entered := callState initial s
  have a : entered.regs.read 0#5 = localId initial := (write_other s 30 0 _ _ (by decide)).trans ready.left
  have b : entered.regs.read 1#5 = node initial := (write_other s 30 1 _ _ (by decide)).trans ready.right
  have n : entered.regs.read 2#5 = 32#64 := (write_other s 30 2 _ _ (by decide)).trans ready.width
  have link : entered.regs.read 30#5 = sitePC initial.pc 15 := write_same s 30 _ _ (by decide)
  have mem : entered.mem = spilled initial := ready.memory
  have image : Discv5.Model.ByteEqual.ARM64.ImageLoaded entered.pc entered.mem := by
    change Discv5.Model.ByteEqual.ARM64.ImageLoaded (equalAddress initial.pc) entered.mem
    rw [mem]
    exact equal_image_after_spills entry
  have rightHome := (entry.writableSeparate (nodeLoan initial) (by simp)).1
  have leftHome := (entry.writableSeparate (localLoan initial) (by simp)).1
  have left : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 0#5)
      (entered.regs.read 2#5).toNat := by
    have loan := read_after_spills entry (saved := savedBytes initial 6) (by rw [saved_length]; decide)
      (local_id_valid entry) leftHome entry.localRead
    rw [a, n, mem]
    intro i hi
    exact read_subspan loan (by change i + 1 ≤ 32; change i < 32 at hi; omega)
  have right : Discv5.Model.ByteEqual.ARM64.readable entered.mem (entered.regs.read 1#5)
      (entered.regs.read 2#5).toNat := by
    have loan := read_after_spills entry (saved := savedBytes initial 6) (by rw [saved_length]; decide)
      entry.nodeValid rightHome entry.nodeRead
    rw [b, n, mem]
    intro i hi
    exact read_subspan loan (by change i + 1 ≤ 104; change i < 32 at hi; omega)
  refine ⟨image, entry.codeValid _ (equal_code initial.pc), ready.cursor.live, ?_, ?_,
    left, right, ?_, ?_, ?_, ?_⟩
  · change (Region.mk (entered.regs.read 0#5) (entered.regs.read 2#5).toNat).Valid
    rw [a, n]
    exact local_id_valid entry
  · change (Region.mk (entered.regs.read 1#5) (entered.regs.read 2#5).toNat).Valid
    rw [b, n]
    exact node_id_valid entry
  · change s.sp.toNat % 16 = 0
    rw [ready.stack, frame_base_nat entry]
    have := entry.stackLower
    have := entry.stackAligned
    omega
  · change (entered.regs.read 30#5).toNat % 4 = 0
    rw [link]
    exact (ready.cursor.loaded 15).1
  · change entered.mem.canExec (entered.regs.read 30#5) 4 = true
    rw [link]
    exact (ready.cursor.loaded 15).2.1
  · intro i same
    change entered.regs.read 30#5 = _ at same
    have caller := offset_in (caller_valid entry) (show 60 < (callerCode initial.pc).size by
      change 60 < 292
      decide)
    apply code_distinct entry _ (offset_in (entry.codeValid _ (equal_code initial.pc)) (by
      change 4 * i.val < 44
      have := i.isLt
      omega))
    rw [link] at same
    exact same ▸ caller

set_option maxRecDepth 5000 in
theorem call_local_compare {initial s : State}
    (callee : Discv5.Requirements.ByteEqual.ARM64.Expected)
    (entry : Entry initial) (ready : Prepared initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s (localCheckEvents initial) t ∧ Compared initial s t := by
  let entered := callState initial s
  have call := compare_entry entry ready
  have a : entered.regs.read 0#5 = localId initial := (write_other s 30 0 _ _ (by decide)).trans ready.left
  have b : entered.regs.read 1#5 = node initial := (write_other s 30 1 _ _ (by decide)).trans ready.right
  have n : entered.regs.read 2#5 = 32#64 := (write_other s 30 2 _ _ (by decide)).trans ready.width
  have link : entered.regs.read 30#5 = sitePC initial.pc 15 := write_same s 30 _ _ (by decide)
  have mem : entered.mem = spilled initial := ready.memory
  obtain ⟨execution, _, returned, _⟩ :=
    Discv5.Model.ByteEqual.ARM64.replay entered call.loaded call.running call.leftReadable call.rightReadable
  let t := Discv5.Model.ByteEqual.ARM64.executeCall entered
  have completed : Discv5.Requirements.ByteEqual.ARM64.Completed entered t _ := ⟨execution, returned⟩
  have value := callee.reference entered t _ call completed
  obtain ⟨ret, kept, _⟩ := callee.abi entered t _ call completed
  have traceKept := congrArg State.trace kept.ambientEq
  have oracleKept := congrArg State.oracleIdx kept.ambientEq
  have io : IOFrame initial t := ready.cursor.io.trans (t := entered) ⟨traceKept, oracleKept⟩
  have native := inline_equal entry execution
  rw [a, b, n] at native
  refine ⟨t, (invoke_local_compare entry ready).append native,
    ⟨⟨?_, ret.trans link, kept.status.trans ready.cursor.live, io⟩,
      kept.memory.trans mem, kept.stack.trans ready.stack, ?_, ?_⟩⟩
  · exact kept.memory.symm ▸ ready.cursor.loaded
  · change t.regs.read 0#5 = Discv5.Requirements.ByteEqual.ARM64.referenceResult entered at value
    unfold Discv5.Requirements.ByteEqual.ARM64.referenceResult Discv5.Requirements.ByteEqual.ARM64.left
      Discv5.Requirements.ByteEqual.ARM64.right Discv5.Requirements.ByteEqual.ARM64.count at value
    rw [a, b, n, mem] at value
    exact value
  · intro r low high
    by_cases zero : r = 31#5
    · subst r; rfl
    · have distinct (q : BitVec 5) (small : q.toNat < 6) : r ≠ q := by
        intro h; rw [h] at low; omega
      have linkReg : r ≠ 30#5 := by
        intro h; rw [h] at high; contradiction
      have after : t.readReg64 (.gpr r) = entered.readReg64 (.gpr r) := by
        simpa only [State.readReg64, show (r == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
          Bool.false_eq_true, if_false] using kept.registers r
          (distinct 0 (by decide)) (distinct 1 (by decide)) (distinct 2 (by decide))
          (distinct 3 (by decide)) (distinct 4 (by decide)) (distinct 5 (by decide))
      exact after.trans (write_other s 30 r _ _ linkReg)

private theorem id_after_spills {s : State} (entry : Entry s) {region : Region}
    (valid : region.Valid) (width : 32 ≤ region.size) (apart : region.Disjoint (stack s)) :
    identifier (spilled s) region.base = identifier s.mem region.base := by
  apply identifier_eq_of_bytes
  intro j hj
  have same : (spilled s).cells (region.base + BitVec.ofNat 64 j) =
      s.mem.cells (region.base + BitVec.ofNat 64 j) :=
    frame_write_outside entry (by rw [saved_length]; decide)
      (apart _ (offset_in valid (by omega)))
  unfold Memory.read8
  rw [same]

theorem compared_reference {initial s t : State} (entry : Entry initial) (checked : Compared initial s t) :
    t.readReg64 .x0 = (if identifier initial.mem (localId initial) = identifier initial.mem (node initial)
      then 1 else 0) := by
  have localBytes := id_after_spills entry (local_id_valid entry) (by change 32 ≤ 32; decide)
    (entry.writableSeparate (localLoan initial) (by simp)).1
  have nodeBytes := id_after_spills entry entry.nodeValid (by change 32 ≤ 104; decide)
    (entry.writableSeparate (nodeLoan initial) (by simp)).1
  rw [checked.result, equal_reference]
  change (if identifier (spilled initial) (localLoan initial).base =
      identifier (spilled initial) (nodeLoan initial).base then 1#64 else 0#64) = _
  rw [localBytes, nodeBytes]
  rfl

end Discv5.CandidateInsert.ARM64
