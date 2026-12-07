import Proofs.Discv5CandidateInsertARM64Order
import Proofs.Discv5CloserARM64Replay
import Requirements.Discv5CloserARM64

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other write_mem)

def closerCode (base : Address) : Region := ⟨closerAddress base, 68⟩

private theorem closer_code (base : Address) : closerCode base ∈ code base := by simp [code, closerCode]

private theorem closer_before_caller {s : State} (entry : Entry s) :
    (closerCode s.pc).Disjoint (callerCode s.pc) := by
  intro p callee caller
  change (s.pc - 80#64).toNat ≤ p.toNat ∧ p.toNat < (s.pc - 80#64).toNat + 68 at callee
  change s.pc.toNat ≤ p.toNat ∧ p.toNat < s.pc.toNat + 292 at caller
  have below := entry.codeBelow
  rw [BitVec.toNat_sub_of_le (show (80#64).toNat ≤ s.pc.toNat by change 80 ≤ _; omega)] at callee
  change _ ∧ p.toNat < s.pc.toNat - 80 + 68 at callee
  omega

def closerEnter (initial current : State) : State :=
  writeAt current 30 (sitePC initial.pc 30) (closerAddress initial.pc)

theorem invoke_closer {initial before s : State} {i : Nat} (entry : Entry initial)
    (ready : CloserReady initial before i s) :
    Replay initial.pc (returnPC initial) s [event initial.pc 29] (closerEnter initial s) := by
  have effect : (program initial.pc).evalInst instructions[29]! s = closerEnter initial s := by
    change ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-196#64))) = _
    rw [ready.scan.cursor.here, site_add initial.pc 29 30 4#64 rfl, (linked_targets initial.pc).2.2.1]
    rfl
  have step := retire_at entry 29 ready.scan.cursor.loaded ready.scan.cursor.live ready.scan.cursor.here effect
  have observed : observe initial.pc s instructions[(29 : Site).val]! = event initial.pc 29 := by
    change Discv5.Bucket.ARM64.Access.mk s.pc none none = _
    exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.scan.cursor.here
  rwa [observed] at step

private theorem closer_image_after_find {initial pre before : State} (entry : Entry initial)
    (found : FindReturned initial pre before) :
    Discv5.Model.Closer.ARM64.ImageLoaded (closerAddress initial.pc) before.mem := by
  intro site
  obtain ⟨aligned, exec, body⟩ := entry.closerImage site
  have same := code_after_find entry found (closer_code initial.pc) (i := site.val) (by
    have := site.isLt
    change 4 * site.val + 4 ≤ 68
    omega)
  exact ⟨aligned, same.1.trans exec, same.2.trans body⟩

private theorem extent32 {a : Address} {n : Nat} (extent : (Region.mk a n).Valid) (short : 32 ≤ n) :
    (Region.mk a 32).Valid := by
  change a.toNat + n ≤ 2^64 at extent
  change a.toNat + 32 ≤ 2^64
  omega

theorem closer_entry {initial pre before s : State} {index : Nat} (entry : Entry initial)
    (found : FindReturned initial pre before) (ready : CloserReady initial before index s) (inside : index < capacity) :
    Discv5.Requirements.Closer.ARM64.Entry (closerEnter initial s) := by
  let entered := closerEnter initial s
  have mem : entered.mem = before.mem := ready.scan.frame.memory
  have live : entered.status = .Running := ready.scan.cursor.live
  have link : entered.readReg64 .lr = sitePC initial.pc 30 := write_same s 30 _ _ (by decide)
  have left : entered.readReg64 .x0 = node initial :=
    (write_other s 30 0 _ _ (by decide)).trans ready.left
  have right : entered.readReg64 .x1 = slot initial index :=
    (write_other s 30 1 _ _ (by decide)).trans ready.right
  have target : entered.readReg64 .x2 = lookup initial :=
    (write_other s 30 2 _ _ (by decide)).trans ready.target
  have allNode := read_after_find entry found entry.nodeValid
    (entry.writableSeparate (nodeLoan initial) (by simp)).1 entry.nodeRead
  have allLookup := read_after_find entry found entry.lookupValid entry.stackLookup entry.lookupRead
  have allSlot : before.mem.canRead (slot initial index) 112 = true := by
    rw [slot_offset]
    apply read_subspan allLookup
    change index < 16 at inside
    change 56 + 112*index + 112 ≤ 1848
    omega
  refine {
    loaded := mem.symm ▸ closer_image_after_find entry found
    codeValid := entry.codeValid _ (closer_code initial.pc)
    live := live
    leftValid := ?_
    rightValid := ?_
    targetValid := ?_
    leftRead := ?_
    rightRead := ?_
    targetRead := ?_
    stackAligned := ?_
    returnAligned := ?_
    returnExecutable := ?_
    returnOutside := ?_ }
  · change (Region.mk (entered.readReg64 .x0) 32).Valid
    rw [left]
    exact node_id_valid entry
  · change (Region.mk (entered.readReg64 .x1) 32).Valid
    rw [right]
    exact extent32 (slot_valid entry inside) (by decide)
  · change (Region.mk (entered.readReg64 .x2) 32).Valid
    rw [target]
    exact extent32 entry.lookupValid (by decide)
  · intro j hj
    change entered.mem.canRead (entered.readReg64 .x0 + BitVec.ofNat 64 (8*j)) 8 = true
    rw [left, mem]
    exact read_subspan allNode (by change 8*j + 8 ≤ 104; omega)
  · intro j hj
    change entered.mem.canRead (entered.readReg64 .x1 + BitVec.ofNat 64 (8*j)) 8 = true
    rw [right, mem]
    exact read_subspan allSlot (by omega)
  · intro j hj
    change entered.mem.canRead (entered.readReg64 .x2 + BitVec.ofNat 64 (8*j)) 8 = true
    rw [target, mem]
    exact read_subspan allLookup (by change 8*j + 8 ≤ 1848; omega)
  · change s.sp.toNat % 16 = 0
    rw [ready.scan.frame.stack, frame_base_nat entry]
    have := entry.stackLower
    have := entry.stackAligned
    omega
  · change (entered.readReg64 .lr).toNat % 4 = 0
    rw [link]
    exact (ready.scan.cursor.loaded 30).1
  · change entered.mem.canExec (entered.readReg64 .lr) 4 = true
    rw [link]
    exact (ready.scan.cursor.loaded 30).2.1
  · intro j same
    change entered.readReg64 .lr = _ at same
    rw [link] at same
    have here := offset_in (caller_valid entry) (show 120 < (callerCode initial.pc).size by change 120 < 292; decide)
    apply closer_before_caller entry _ ?_ here
    change (closerCode initial.pc).Contains (sitePC initial.pc 30)
    rw [same]
    exact offset_in (entry.codeValid _ (closer_code initial.pc)) (by
      have := j.isLt
      change 4 * j.val < 68
      omega)

def closerAccess (e : Discv5.Model.Closer.ARM64.Observation) : Access := ⟨e.1, e.2, none⟩

private theorem closer_compatible (base : Address) (s : State) (i : Fin 17) :
    let instruction := Discv5.Model.Closer.ARM64.instructions[i.val]!
    (program base).evalInst instruction s =
      (Discv5.Model.Closer.ARM64.program (closerAddress base)).evalInst instruction s ∧
    observe base s instruction = closerAccess (Discv5.Model.Closer.ARM64.observe instruction s) := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨
      i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 := by omega
  dsimp
  rcases sites with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; exact ⟨rfl, rfl⟩

private theorem inline_closer {initial s t : State} {trace : List Discv5.Model.Closer.ARM64.Observation}
    (entry : Entry initial) (run : Discv5.Model.Closer.ARM64.Replay (closerAddress initial.pc) s trace t) :
    Replay initial.pc (returnPC initial) s (trace.map closerAccess) t := by
  induction run with
  | done => exact .done _
  | @next before after tail i atPC live fetched _ ih =>
    have current : (closerCode initial.pc).Contains before.pc := by
      rw [atPC]
      exact offset_in (entry.codeValid _ (closer_code initial.pc)) (by
        change 4 * i.val < 68
        have := i.isLt
        omega)
    have allowed : before.pc ≠ returnPC initial := by
      intro eq
      apply (entry.returnOutside 0 (by decide)).1 _ (closer_code initial.pc)
      simpa [← eq] using current
    have compatible := closer_compatible initial.pc before i
    simp only [List.map_cons, ← compatible.2]
    exact .next live allowed fetched (compatible.1.symm ▸ ih)

def closerTrace (initial current : State) : List Access :=
  let entered := closerEnter initial current
  event initial.pc 29 :: (Discv5.Model.Closer.ARM64.callTrace entered.pc
    (entered.readReg64 .x0) (entered.readReg64 .x1) (entered.readReg64 .x2) entered.mem).map closerAccess

def canonicalCloserTrace (initial : State) (index : Nat) : List Access :=
  event initial.pc 29 :: (Discv5.Model.Closer.ARM64.callTrace (closerAddress initial.pc)
    (node initial) (slot initial index) (lookup initial) initial.mem).map closerAccess

theorem word_from_bytes {m n : Memory} {a b : Address} (same : ∀ j < 32,
    m.read8 (a + BitVec.ofNat 64 j) = n.read8 (b + BitVec.ofNat 64 j)) {i : Nat} (valid : i < 4) :
    Discv5.Model.Closer.ARM64.word m a i = Discv5.Model.Closer.ARM64.word n b i := by
  unfold Discv5.Model.Closer.ARM64.word Discv5.Model.Closer.ARM64.offset
  apply congrArg rev64
  have octet (j : Nat) (bound : j < 8) :
      m.read8 (a + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) =
        n.read8 (b + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same (8*i+j) (by omega)
  unfold Memory.read64
  rw [octet 0 (by decide), octet 1 (by decide), octet 2 (by decide), octet 3 (by decide),
    octet 4 (by decide), octet 5 (by decide), octet 6 (by decide), octet 7 (by decide)]

theorem closer_trace_fixed {initial pre before s : State} {index : Nat} (entry : Entry initial)
    (found : FindReturned initial pre before) (ready : CloserReady initial before index s) (valid : index < capacity) :
    closerTrace initial s = canonicalCloserTrace initial index := by
  let entered := closerEnter initial s
  have left : entered.readReg64 .x0 = node initial := (write_other s 30 0 _ _ (by decide)).trans ready.left
  have right : entered.readReg64 .x1 = slot initial index := (write_other s 30 1 _ _ (by decide)).trans ready.right
  have target : entered.readReg64 .x2 = lookup initial := (write_other s 30 2 _ _ (by decide)).trans ready.target
  have memory : entered.mem = before.mem := ready.scan.frame.memory
  have base : entered.pc = closerAddress initial.pc := rfl
  unfold closerTrace canonicalCloserTrace
  change event initial.pc 29 :: (Discv5.Model.Closer.ARM64.callTrace entered.pc (entered.readReg64 .x0)
    (entered.readReg64 .x1) (entered.readReg64 .x2) entered.mem).map closerAccess = _
  rw [base, left, right, target, memory]
  apply congrArg (fun trace : List Discv5.Model.Closer.ARM64.Observation => event initial.pc 29 :: trace.map closerAccess)
  unfold Discv5.Model.Closer.ARM64.callTrace
  apply congrArg ((closerAddress initial.pc, none) :: ·)
  apply Discv5.Model.Closer.ARM64.loopTrace_congr
  intro i lower upper
  refine ⟨word_from_bytes ?_ (by omega), word_from_bytes ?_ (by omega)⟩ <;> intro j inside
  · have nodeByte : (nodeLoan initial).Contains (node initial + BitVec.ofNat 64 j) :=
      offset_in entry.nodeValid (by change j < 104; omega)
    have outside := (entry.writableSeparate _ (by simp)).1 _ nodeByte
    unfold Memory.read8
    rw [cells_after_find entry found outside]
  · have slotByte := slot_in_lookup entry valid (show j < 112 by omega)
    have outside := entry.stackLookup _ slotByte
    unfold Memory.read8
    rw [cells_after_find entry found outside]

structure CloserReturned (initial before : State) (index : Nat) (current : State) : Prop where
  scan : OrderCursor initial before 30 index current
  value : current.readReg64 .x0 = Reference.Closer.compare
    (identifier initial.mem (node initial)) (identifier initial.mem (slot initial index))
    (identifier initial.mem (lookup initial))

private theorem identifier_after_find {initial pre before : State} (entry : Entry initial)
    (run : FindReturned initial pre before) {address : Address}
    (within : ∀ j < 32, ¬(stack initial).Contains (address + BitVec.ofNat 64 j)) :
    identifier before.mem address = identifier initial.mem address := by
  apply identifier_eq_of_bytes
  intro j limited
  unfold Memory.read8
  rw [cells_after_find entry run (within j limited)]

set_option maxHeartbeats 900000 in
theorem call_closer {initial pre before s : State} {i : Nat}
    (callee : Discv5.Requirements.Closer.ARM64.Expected) (entry : Entry initial)
    (found : FindReturned initial pre before) (ready : CloserReady initial before i s) (inside : i < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s (closerTrace initial s) t ∧ CloserReturned initial before i t := by
  let entered := closerEnter initial s
  have calleeEntry := closer_entry entry found ready inside
  obtain ⟨t, execution, ret, _⟩ := Discv5.Model.Closer.ARM64.replay entered calleeEntry.loaded
    calleeEntry.live calleeEntry.leftRead calleeEntry.rightRead calleeEntry.targetRead
  have done : Discv5.Requirements.Closer.ARM64.Completed entered t _ := ⟨execution.raw, ret⟩
  have outcome := callee.reference entered t _ calleeEntry done
  obtain ⟨returned, kept, stackEq⟩ := callee.abi entered t _ calleeEntry done
  have traceKept := congrArg State.trace kept.ambientEq
  have oracleKept := congrArg State.oracleIdx kept.ambientEq
  have io : IOFrame initial t := ready.scan.cursor.io.trans (t := entered) ⟨traceKept, oracleKept⟩
  have link : entered.readReg64 .lr = sitePC initial.pc 30 := write_same s 30 _ _ (by decide)
  have mem : entered.mem = before.mem := ready.scan.frame.memory
  have reg (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat < 30) : t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have nonVolatile : ¬ Discv5.Model.Closer.ARM64.clobbered r := by
      rintro (rfl | rfl | rfl | rfl | rfl) <;> simp at lo
    have normal : r ≠ 31#5 := by intro same; rw [same] at hi; contradiction
    have notLink : r ≠ 30#5 := by intro same; rw [same] at hi; contradiction
    have held : t.readReg64 (.gpr r) = entered.readReg64 (.gpr r) := by
      simpa only [State.readReg64, show (r == 31#5) = false from beq_eq_false_iff_ne.mpr normal,
        Bool.false_eq_true, if_false] using kept.registers r nonVolatile
    exact held.trans (write_other s 30 r _ _ notLink)
  have actual := inline_closer entry execution.raw
  refine ⟨t, (invoke_closer entry ready).append actual, ⟨⟨⟨?_, returned.trans link,
    kept.live.trans ready.scan.cursor.live, io⟩, ?_, ?_⟩, ?_⟩⟩
  · exact kept.memory.symm ▸ ready.scan.cursor.loaded
  · refine ⟨kept.memory.trans mem, stackEq.trans ready.scan.frame.stack,
      (reg 19 (by decide) (by decide)).trans ready.scan.frame.lookupReg,
      (reg 20 (by decide) (by decide)).trans ready.scan.frame.nodeReg,
      (reg 22 (by decide) (by decide)).trans ready.scan.frame.countReg⟩
  · exact (reg 21 (by decide) (by decide)).trans ready.scan.indexReg
  · have a : entered.readReg64 .x0 = node initial :=
      (write_other s 30 0 _ _ (by decide)).trans ready.left
    have b : entered.readReg64 .x1 = slot initial i :=
      (write_other s 30 1 _ _ (by decide)).trans ready.right
    have c : entered.readReg64 .x2 = lookup initial :=
      (write_other s 30 2 _ _ (by decide)).trans ready.target
    unfold Discv5.Requirements.Closer.ARM64.referenceResult Discv5.Requirements.Closer.ARM64.left
      Discv5.Requirements.Closer.ARM64.right Discv5.Requirements.Closer.ARM64.target at outcome
    change t.readReg64 .x0 = Reference.Closer.compare (identifier entered.mem (entered.readReg64 .x0))
      (identifier entered.mem (entered.readReg64 .x1)) (identifier entered.mem (entered.readReg64 .x2)) at outcome
    rw [a, b, c, mem] at outcome
    have leftStable := identifier_after_find entry found (address := node initial) (fun j hj =>
      (entry.writableSeparate (nodeLoan initial) (by simp)).1 _
        (offset_in entry.nodeValid (by change j < 104; omega)))
    have rightStable := identifier_after_find entry found (address := slot initial i) (fun j hj =>
      entry.stackLookup _ (slot_in_lookup entry inside (by omega)))
    have targetStable := identifier_after_find entry found (address := lookup initial) (fun j hj =>
      entry.stackLookup _ (offset_in entry.lookupValid (by change j < 1848; omega)))
    rwa [leftStable, rightStable, targetStable] at outcome

end Discv5.CandidateInsert.ARM64
