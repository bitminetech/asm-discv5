import ImportedProofs.Secp256k1PointMul.ARM64.Prepare
import ImportedProofs.Secp256k1PointMul.ARM64.Initialize
import ImportedProofs.Secp256k1PointMul.ARM64.Mask
import ImportedProofs.Secp256k1PointMul.ARM64.Select

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Secp256k1PointDouble (Valid)
open Secp256k1PointAdd.ARM64 (Input)

def iterationCount : Nat := 3 + Secp256k1PointDouble.ARM64.instructionCount +
  4 + Secp256k1PointAdd.ARM64.instructionCount + 7 + 9 * 12 + 2

structure RoundState {base : Word} (inv : Invocation base) (s : Arm64.State) (remaining : Nat) : Prop where
  active : Active inv s
  pc : s.pc = base + (if remaining = 0 then 260 else 160)
  destination : s.readReg64 .x19 = (destination inv.cpu).base
  scalar : s.readReg64 .x20 = (scalar inv.cpu).base
  counter : s.readReg64 .x21 = BitVec.ofNat 64 (remaining - 1) ∨ remaining = 0
  platform : s.readReg64 .x18 = inv.cpu.readReg64 .x18
  spilled : SpillIntact inv.cpu s.mem
  sourceReduced : Reduced s.mem (basePoint inv.cpu).base
  sourcePoint : pointAt s.mem (basePoint inv.cpu).base = pointAt inv.cpu.mem (source inv.cpu).base
  accumulatorReduced : Reduced s.mem (accumulator inv.cpu).base
  accumulatorPoint : Accumulates (pointAt inv.cpu.mem (source inv.cpu).base)
    (scalarAt inv.cpu / 2 ^ remaining) (pointAt s.mem (accumulator inv.cpu).base)

theorem reduced_equal {m n : Arm64.Memory} {r : Region} (valid : r.Valid) (extent : r.bytes = 96)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) (reduced : Reduced n r.base) :
    Reduced m r.base := by
  have x := value_equal valid 0 (by omega) same
  have y := value_equal valid 32 (by omega) same
  have z := value_equal valid 64 (by omega) same
  have a : ValueAt m r.base = ValueAt n r.base := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using x
  exact ⟨a.symm ▸ reduced.x, y.symm ▸ reduced.y, z.symm ▸ reduced.z⟩

theorem local_spill {base : Word} (inv : Invocation base) (region : Local) :
    (localRegion inv.cpu region).Disjoint (spill inv.cpu) :=
  regionSlices_disjoint _ _ _ _ _ inv.stackValid (by cases region <;> decide)
    (by change 832 + 96 ≤ 928; decide)

theorem child_spill {base : Word} (inv : Invocation base) {bytes : Nat} (fit : bytes ≤ 544) :
    (childStack inv.cpu bytes).Disjoint (spill inv.cpu) :=
  regionSlices_disjoint _ _ _ _ _ inv.stackValid (by omega) (by change 832 + 96 ≤ 928; decide)

private theorem mask_registers (s : Arm64.State) : CoreRegisters s (runDecoded maskCode s) := by
  let q := runDecoded scalarPrefix s
  let u := execute scalarShift q
  have a := decoded_register_frame coreRegister scalarPrefix s (by decide +kernel)
  have b : CoreRegisters q u := by
    unfold u
    rw [shift_effect]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have c := decoded_register_frame coreRegister scalarTail u (by decide +kernel)
  have front : CoreRegisters s q := ⟨a.regs 18 rfl, a.regs 19 rfl, a.regs 20 rfl, a.regs 21 rfl⟩
  have tail : CoreRegisters u (runDecoded scalarTail u) :=
    ⟨c.regs 18 rfl, c.regs 19 rfl, c.regs 20 rfl, c.regs 21 rfl⟩
  simp only [maskCode, run_append]
  exact (front.trans b).trans tail

private theorem latch_preserves (s : Arm64.State) :
    let t := runDecoded roundLatchCode s
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.readReg64 .x18 = s.readReg64 .x18 ∧ t.sp = s.sp := by
  have frame := decoded_register_frame (fun r => r == 18 || r == 19 || r == 20)
    roundLatchCode s (by decide +kernel)
  refine ⟨frame.regs 19 rfl, frame.regs 20 rfl, frame.regs 18 rfl, ?_⟩
  simp [roundLatchCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub]
  repeat' split
  all_goals rfl

def prefixEvents (args : List Arm64.Instr) (jump : Arm64.Instr) (s : Arm64.State) :
    List InstructionObservation := decodedEvents args s ++ [instructionObservation jump (runDecoded args s)]

structure RoundTrace {base : Word} {s : Arm64.State} (inv : Invocation base) (i : Fin 256)
    (events : List InstructionObservation) (out : Arm64.State) : Prop where
  phases : ∃ (doubled added : Arm64.State) (twiceTrace plusTrace : List InstructionObservation)
    (dReady : DoubleReady inv (doubleEntry s)) (aReady : AddReady inv (addEntry doubled)),
    DoubleEffect dReady twiceTrace doubled ∧ AddEffect aReady plusTrace added ∧
    CoreRegisters s added ∧
    SelectInput (runDecoded maskCode added) ((scalarAt inv.cpu).testBit i.val) ∧
    out = runDecoded roundLatchCode (selectPrefix (runDecoded maskCode added) 12) ∧
    events = ((((((prefixEvents doubleArguments doubleJump s ++ twiceTrace) ++
      prefixEvents addArguments addJump doubled) ++ plusTrace) ++ maskEvents added) ++
      selectEvents (runDecoded maskCode added) 12) ++
      decodedEvents roundLatchCode (selectPrefix (runDecoded maskCode added) 12))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_round {base : Word} {s : Arm64.State} (inv : Invocation base)
    (i : Fin 256) (begin : RoundState inv s (i.val + 1)) :
    ∃ events t, LinkedExecution (images base) s events t ∧
      events.length = iterationCount ∧ RoundState inv t i.val ∧ RoundTrace (s := s) inv i events t := by
  have pc : s.pc = base + 160 := by simpa using begin.pc
  have index : s.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    rcases begin.counter with h | h
    · simpa using h
    · omega
  obtain ⟨doubling, regsD, memD, prepD, lenD⟩ :=
    prepare_double inv begin.active pc begin.accumulatorReduced begin.accumulatorPoint.1
  obtain ⟨ed', doubled, d⟩ := double_call doubling
  have doubledRegs := regsD.trans (CoreRegisters.ofCallee d.platform d.registers)
  have p0 : doubled.pc = base + 172 := d.pc
  have preserveBaseD (p : Word) (hp : (basePoint inv.cpu).Contains p) :
      doubled.mem.cells p = s.mem.cells p := by
    rw [d.frame p (fun hs => child_stack_disjoint inv.stackValid (by decide) .base p ⟨hs, hp⟩)
      (fun ha => local_disjoint inv.stackValid (by decide : Local.accumulator ≠ .base) p ⟨ha, hp⟩), memD]
  have baseReduced := reduced_equal (local_valid inv.stackValid .base) rfl preserveBaseD begin.sourceReduced
  have basePointD := point_equal (local_valid inv.stackValid .base) rfl preserveBaseD
  have doubleLaw := d.output
  rw [memD] at doubleLaw
  have reduced : ∀ x, Reduced doubled.mem (argumentRegion inv.cpu x).base := by
    intro x
    cases x
    · exact d.reduced
    · exact baseReduced
  have valid : ∀ x, Valid (pointAt doubled.mem (argumentRegion inv.cpu x).base) := by
    intro x
    cases x
    · exact doubleLaw.1
    · exact (basePointD.trans begin.sourcePoint).symm ▸ inv.point
  obtain ⟨adding, regsA, memA, prepA, lenA⟩ := prepare_add inv d.active p0 reduced valid
  obtain ⟨ea', added, a⟩ := add_call adding
  have addedRegs := (doubledRegs.trans regsA).trans (CoreRegisters.ofCallee a.platform a.registers)
  have fixedAcc (p : Word) (hp : (accumulator inv.cpu).Contains p) :
      added.mem.cells p = doubled.mem.cells p := by
    rw [a.frame p (fun hs => child_stack_disjoint inv.stackValid (by decide) .accumulator p ⟨hs, hp⟩)
      (fun hc => local_disjoint inv.stackValid (by decide : Local.accumulator ≠ .candidate) p ⟨hp, hc⟩), memA]
  have fixedBase (p : Word) (hp : (basePoint inv.cpu).Contains p) :
      added.mem.cells p = s.mem.cells p := by
    rw [a.frame p (fun hs => child_stack_disjoint inv.stackValid (by decide) .base p ⟨hs, hp⟩)
      (fun hc => local_disjoint inv.stackValid (by decide : Local.candidate ≠ .base) p ⟨hc, hp⟩), memA]
    exact preserveBaseD p hp
  have addLaw := a.output
  rw [memA, basePointD, begin.sourcePoint] at addLaw
  let bit := (scalarAt inv.cpu).testBit i.val
  have maskedScalar := addedRegs.scalar.trans begin.scalar
  have maskedCounter := addedRegs.counter.trans index
  obtain ⟨mask, maskRun, lenM⟩ := execute_mask inv a.active a.pc i maskedScalar maskedCounter
    (scalar_at_limb inv a.active maskedScalar i)
  let selectedInput := runDecoded maskCode added
  have maskActive : Active inv selectedInput := a.active.advance maskRun
    (mask.status.trans a.active.live) mask.stack (fun p _ => congrArg (fun m => m.cells p) mask.memory)
  have selectPC : selectedInput.pc = base + BitVec.ofNat 64 selectOffset := by
    rw [mask.pc, a.pc, BitVec.add_assoc]
    rfl
  have ready : SelectInput selectedInput bit :=
    select_input maskActive mask.cursor mask.mask (mask.candidate.trans (congrArg (· + 96) mask.stack.symm))
  obtain ⟨selectedRun, lenS⟩ := select_replay bit ready selectPC maskActive.loaded maskActive.live 12 (by decide)
  let chosen := selectPrefix selectedInput 12
  have picked := selectPrefix_effect selectedInput bit ready 12 (by decide)
  have selectFrame := selection_frame maskActive ready
  have chosenActive : Active inv chosen := maskActive.advance selectedRun (picked.status.trans maskActive.live)
    picked.stack (fun p hp => selectFrame p (fun h => hp (local_inside inv.stackValid _ _ h)))
  have beforeLatch : chosen.pc = base + 252 := by
    rw [picked.pc, if_neg (by decide : ¬12 < 12), selectPC, BitVec.add_assoc]
    rfl
  have indexAtLatch := picked.index.trans (mask.counter.trans maskedCounter)
  let result := runDecoded roundLatchCode chosen
  obtain ⟨lpc, lindex, lmem, lstatus⟩ := round_latch_effect chosen i indexAtLatch
  obtain ⟨lout, lscalar, lplatform, lsp⟩ := latch_preserves chosen
  have latchRun := wrapper_fragment round_latch_decodes beforeLatch chosenActive.loaded
    (lstatus.trans chosenActive.live)
  have done := ((((((prepD.append d.run).append prepA).append a.run).append maskRun).append selectedRun).append latchRun)
  have frame (p : Word) (away : ¬(accumulator inv.cpu).Contains p) :
      result.mem.cells p = added.mem.cells p := by
    rw [lmem, selectFrame p away, mask.memory]
  have accAt : (accumulator inv.cpu).base = selectedInput.sp := by
    rw [local_base, maskActive.stackAt]
    simp [Local.offset, coreSP]
  have candAt : (candidate inv.cpu).base = selectedInput.sp + 96#64 := by
    rw [local_base, maskActive.stackAt]
    rfl
  obtain ⟨vx, vy, vz⟩ := select_values selectedInput bit ready
  have selectionAddress : selectedInput.sp + (if bit then 96#64 else 0#64) =
      (if bit then (candidate inv.cpu).base else (accumulator inv.cpu).base) := by
    rw [candAt, accAt]
    cases h : bit <;> simp
  have valX : ValueAt result.mem (accumulator inv.cpu).base =
      ValueAt added.mem (if bit then (candidate inv.cpu).base else (accumulator inv.cpu).base) := by
    rw [lmem, accAt, vx, mask.memory, selectionAddress, accAt]
  have valY : ValueAt result.mem ((accumulator inv.cpu).base + 32) =
      ValueAt added.mem ((if bit then (candidate inv.cpu).base else (accumulator inv.cpu).base) + 32) := by
    rw [lmem, accAt, vy, mask.memory, selectionAddress, accAt]
  have valZ : ValueAt result.mem ((accumulator inv.cpu).base + 64) =
      ValueAt added.mem ((if bit then (candidate inv.cpu).base else (accumulator inv.cpu).base) + 64) := by
    rw [lmem, accAt, vz, mask.memory, selectionAddress, accAt]
  have chosenReduced : Reduced result.mem (accumulator inv.cpu).base := by
    have old := reduced_equal (local_valid inv.stackValid .accumulator) rfl fixedAcc d.reduced
    have chosen : Reduced added.mem (if bit then (candidate inv.cpu).base else (accumulator inv.cpu).base) := by
      cases bit
      · exact old
      · exact a.reduced
    exact ⟨valX.symm ▸ chosen.x, valY.symm ▸ chosen.y, valZ.symm ▸ chosen.z⟩
  have chosenPoint : pointAt result.mem (accumulator inv.cpu).base =
      (if bit then pointAt added.mem (candidate inv.cpu).base else pointAt doubled.mem (accumulator inv.cpu).base) := by
    change Secp256k1PointDouble.montgomeryPoint (ValueAt result.mem (accumulator inv.cpu).base)
      (ValueAt result.mem ((accumulator inv.cpu).base + 32))
      (ValueAt result.mem ((accumulator inv.cpu).base + 64)) = _
    rw [valX, valY, valZ]
    have unchanged := point_equal (local_valid inv.stackValid .accumulator) rfl fixedAcc
    cases h : bit
    · exact unchanged
    · rfl
  have finalRegs := (addedRegs.trans (mask_registers added)).trans
    ⟨picked.platform, picked.destination, picked.scalar, picked.index⟩
  refine ⟨_, result, done, ?_, ⟨chosenActive.advance latchRun (lstatus.trans chosenActive.live) lsp
    (fun p _ => congrArg (fun m => m.cells p) lmem), ?_,
    lout.trans (finalRegs.output.trans begin.destination),
    lscalar.trans (finalRegs.scalar.trans begin.scalar), ?_,
    lplatform.trans (finalRegs.platform.trans begin.platform), ?_, ?_, ?_, chosenReduced, ?_⟩, ⟨doubled, added, ed', ea', doubling, adding, d, a, addedRegs, ready, rfl, rfl⟩⟩
  · obtain ⟨_, hd⟩ := d.observed
    obtain ⟨_, ha⟩ := a.observed
    simp only [List.length_append, decodedEvents_length, lenD, hd.steps, lenA, ha.steps, lenM, lenS,
      iterationCount, roundLatchCode, List.length_cons, List.length_nil]
  · rw [lpc, beforeLatch]
    by_cases z : i.val = 0
    · rw [if_pos z, if_neg (by omega : ¬0 < i.val)]
      simp only [BitVec.add_assoc]
      rfl
    · rw [if_neg z, if_pos (by omega : 0 < i.val)]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
  · by_cases z : i.val = 0
    · exact Or.inr z
    · refine Or.inl ?_
      rw [lindex, indexAtLatch, BitVec.sub_eq_add_neg]
      have eq : i.val = (i.val - 1) + 1 := by omega
      have convert : BitVec.ofNat 64 i.val = BitVec.ofNat 64 (i.val - 1) + 1#64 := by
        rw [← BitVec.ofNat_add, ← eq]
      rw [convert, BitVec.add_assoc]
      exact BitVec.add_zero _
  · intro p hp
    rw [frame p (fun hh => local_spill inv .accumulator p ⟨hh, hp⟩),
      a.frame p (fun hs => child_spill inv (by decide) p ⟨hs, hp⟩)
        (fun hc => local_spill inv .candidate p ⟨hc, hp⟩), memA,
      d.frame p (fun hs => child_spill inv (by decide) p ⟨hs, hp⟩)
        (fun hr => local_spill inv .accumulator p ⟨hr, hp⟩), memD]
    exact begin.spilled p hp
  · exact reduced_equal (local_valid inv.stackValid .base) rfl
      (fun p hp => (frame p (fun ha => local_disjoint inv.stackValid
        (by decide : Local.accumulator ≠ .base) p ⟨ha, hp⟩)).trans (fixedBase p hp)) begin.sourceReduced
  · exact (point_equal (local_valid inv.stackValid .base) rfl
      (fun p hp => (frame p (fun ha => local_disjoint inv.stackValid
        (by decide : Local.accumulator ≠ .base) p ⟨ha, hp⟩)).trans (fixedBase p hp))).trans begin.sourcePoint
  · rw [chosenPoint, ← scalar_prefix_step]
    exact Accumulates.step begin.accumulatorPoint doubleLaw addLaw bit

end Discv5.Imported.Secp256k1PointMul.ARM64
