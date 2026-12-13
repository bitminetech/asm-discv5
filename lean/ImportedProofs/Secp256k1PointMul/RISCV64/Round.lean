import ImportedProofs.Secp256k1PointMul.RISCV64.RoundState
import ImportedProofs.Secp256k1PointMul.RISCV64.MaskReplay

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Secp256k1PointDouble (montgomeryPoint Doubles)
open Secp256k1PointAdd (Adds)

set_option maxRecDepth 16000

def iterationCount : Nat := 3 + Secp256k1PointDouble.RISCV64.stepBound + 4 +
  Secp256k1PointAdd.RISCV64.stepBound + 8 + 120 + 2

private theorem length_observations (code : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

private theorem length_picked (s : CPU) (n : Nat) :
    (pickedEvents s n).length = 10 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pickedEvents, List.length_append, ih, length_observations]
    rw [show selectionCode.length = 10 from rfl, Nat.mul_succ]

private theorem saved_index (r : Reg) (important : r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
    ∃ sl ∈ frameSlots, sl.register = r := by
  rcases important with h | h | h <;> rw [h] <;> decide +kernel

private theorem double_preserves {base : Addr} {inv : Invocation base} {s t : CPU}
    (pc : s.pc = base + 0x9c#64)
    (body : ChildReturn inv (doubleEntry s) t (base + 0xa4#64) 432 .accumulator)
    (r : Reg) (important : r = 9#5 ∨ r = 18#5 ∨ r = 19#5) : t.reg r = s.reg r := by
  obtain ⟨slot, found, eq⟩ := saved_index r important
  have untouched : r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 := by
    rcases important with h | h | h <;> rw [h] <;> decide
  have keep := body.saved slot found
  rw [eq] at keep
  exact keep.trans (double_front_reg pc r untouched)

private theorem add_preserves {base : Addr} {inv : Invocation base} {s t : CPU}
    (pc : s.pc = base + 0xa4#64)
    (body : ChildReturn inv (addEntry s) t (base + 0xae#64) 592 .candidate)
    (r : Reg) (important : r = 9#5 ∨ r = 18#5 ∨ r = 19#5) : t.reg r = s.reg r := by
  obtain ⟨slot, found, eq⟩ := saved_index r important
  have untouched : r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 := by
    rcases important with h | h | h <;> rw [h] <;> decide
  have keep := body.saved slot found
  rw [eq] at keep
  exact keep.trans (add_front_reg pc r untouched)

private theorem picked_point {base : Addr} {s : CPU} {bit : Bool}
    (c : SelectInput base s bit) :
    pointAt (pickedAt s 12).mem (s.reg 2) = if bit then pointAt s.mem (s.reg 2 + 96#64) else pointAt s.mem (s.reg 2) := by
  have x := selection_value c 0
  have y := selection_value c 1
  have z := selection_value c 2
  change ValueAt (pickedAt s 12).mem (s.reg 2 + 0#64) =
    ValueAt s.mem (s.reg 2 + 0#64 + if bit then 96#64 else 0#64) at x
  change ValueAt (pickedAt s 12).mem (s.reg 2 + 32#64) =
    ValueAt s.mem (s.reg 2 + 32#64 + if bit then 96#64 else 0#64) at y
  change ValueAt (pickedAt s 12).mem (s.reg 2 + 64#64) =
    ValueAt s.mem (s.reg 2 + 64#64 + if bit then 96#64 else 0#64) at z
  rw [BitVec.add_zero] at x
  change montgomeryPoint (ValueAt (pickedAt s 12).mem (s.reg 2))
    (ValueAt (pickedAt s 12).mem (s.reg 2 + 32#64))
    (ValueAt (pickedAt s 12).mem (s.reg 2 + 64#64)) = _
  rw [x,y,z]
  cases bit
  · simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
    rfl
  · simp only [if_true]
    change _ = montgomeryPoint (ValueAt s.mem (s.reg 2 + 96#64))
      (ValueAt s.mem (s.reg 2 + 96#64 + 32#64)) (ValueAt s.mem (s.reg 2 + 96#64 + 64#64))
    simp only [BitVec.add_assoc]
    rfl

set_option maxHeartbeats 1200000 in
private theorem picked_reduced {base : Addr} {s : CPU} {bit : Bool}
    (c : SelectInput base s bit) (a : Reduced s.mem (s.reg 2))
    (b : Reduced s.mem (s.reg 2 + 96#64)) :
    Reduced (pickedAt s 12).mem (s.reg 2) := by
  have x := selection_value c 0
  have y := selection_value c 1
  have z := selection_value c 2
  change ValueAt (pickedAt s 12).mem (s.reg 2 + 0#64) =
    ValueAt s.mem (s.reg 2 + 0#64 + if bit then 96#64 else 0#64) at x
  change ValueAt (pickedAt s 12).mem (s.reg 2 + 32#64) =
    ValueAt s.mem (s.reg 2 + 32#64 + if bit then 96#64 else 0#64) at y
  change ValueAt (pickedAt s 12).mem (s.reg 2 + 64#64) =
    ValueAt s.mem (s.reg 2 + 64#64 + if bit then 96#64 else 0#64) at z
  rw [BitVec.add_zero] at x
  refine ⟨?_, ?_, ?_⟩
  · change ValueAt (pickedAt s 12).mem (s.reg 2) < _
    rw [x]
    cases bit
    · simpa only [Bool.false_eq_true, if_false, BitVec.add_zero] using a.x
    · exact b.x
  · change ValueAt (pickedAt s 12).mem (s.reg 2 + 32#64) < _
    rw [y]
    cases bit
    · simpa only [Bool.false_eq_true, if_false, BitVec.add_zero] using a.y
    · simp only [if_true, BitVec.add_assoc]
      change ValueAt s.mem (s.reg 2 + 128#64) < _
      simpa only [BitVec.add_assoc] using b.y
  · change ValueAt (pickedAt s 12).mem (s.reg 2 + 64#64) < _
    rw [z]
    cases bit
    · simpa only [Bool.false_eq_true, if_false, BitVec.add_zero] using a.z
    · simp only [if_true, BitVec.add_assoc]
      change ValueAt s.mem (s.reg 2 + 160#64) < _
      simpa only [BitVec.add_assoc] using b.z

structure RoundTrace {base : Addr} (inv : Invocation base) (s : CPU) (i : Fin 256)
    (events : List (List Access)) : Prop where
  path : ∃ (d a : CPU) (rd : DoubleReady inv (doubleEntry s)) (ra : AddReady inv (addEntry d)),
    d.pc = base + 0xa4#64 ∧ d.reg 2 = coreSP inv.cpu ∧
    a.pc = base + 0xae#64 ∧
    a.reg 19 = BitVec.ofNat 64 i.val ∧
    a.reg 18 = (scalar inv.cpu).base ∧
    let masked := execute maskCode a
    let picked := pickedAt masked 12
    SelectInput base masked ((scalarAt inv.cpu).testBit i.val) ∧ masked.reg 2 = coreSP inv.cpu ∧
    picked.pc = base + 0xee#64 ∧ picked.reg 19 = BitVec.ofNat 64 i.val ∧
    events =
      observations doubleFront s ++ Secp256k1PointDouble.RISCV64.trace (doubleInvocation rd).cpu ++
      observations addFront d ++ Secp256k1PointAdd.RISCV64.trace (addInvocation ra).cpu ++
      observations maskCode a ++ pickedEvents masked 12 ++ observations roundLatchCode picked

set_option maxHeartbeats 4000000 in
theorem run_round {base : Addr} {inv : Invocation base} {s : CPU} (i : Fin 256)
    (before : RoundState inv s (i.val + 1)) :
    ∃ events t, Replay (familyAt base) s events t ∧ events.length = iterationCount ∧
      RoundState inv t i.val ∧ RoundTrace inv s i events := by
  have pc : s.pc = base + 0x9c#64 := by rw [before.pc, roundPC, if_neg (by omega)]
  have idx : s.reg 19 = BitVec.ofNat 64 i.val := by
    rw [before.counter, BitVec.ofNat_add]
    bv_omega
  obtain ⟨frontD, readyD⟩ := double_front pc before.stack before.memory
    ⟨before.accumulatorReduced, before.accumulatorPoint.1⟩
  obtain ⟨d, bodyD, countD, retD, reducedD, lawD⟩ := double_body readyD
  have pathD := frontD.append bodyD
  have memDFront := double_front_mem pc
  have outerD (p : Addr) (away : ¬(stack inv.cpu).Contains p) : d.mem.cells p = s.mem.cells p :=
    (retD.outside (by decide) p away).trans (congrArg (fun m : Memory => m.cells p) memDFront)
  have dBaseCells (p : Addr) (h : (localRegion inv.cpu .base).Contains p) : d.mem.cells p = s.mem.cells p :=
    (retD.keeps_local (by decide) .base (by decide) p h).trans (congrArg (fun m : Memory => m.cells p) memDFront)
  have dBaseReduced := Reduced.congr (local_valid (stack_valid inv) .base) rfl dBaseCells before.baseReduced
  have dBasePoint := (point_agree (local_valid (stack_valid inv) .base) rfl dBaseCells).trans before.basePoint
  have memD := before.memory.keep pathD outerD
  rw [memDFront] at lawD
  obtain ⟨frontA, readyA⟩ := add_front retD.pc retD.stack memD ⟨reducedD, lawD.1⟩
    ⟨dBaseReduced, dBasePoint.symm ▸ inv.point⟩
  obtain ⟨a, bodyA, countA, retA, reducedA, lawA⟩ := add_body readyA
  have pathA := frontA.append bodyA
  have memAFront := add_front_mem retD.pc
  have outerA (p : Addr) (away : ¬(stack inv.cpu).Contains p) : a.mem.cells p = d.mem.cells p :=
    (retA.outside (by decide) p away).trans (congrArg (fun m : Memory => m.cells p) memAFront)
  have memA := memD.keep pathA outerA
  have accCells (p : Addr) (h : (localRegion inv.cpu .accumulator).Contains p) :
      a.mem.cells p = d.mem.cells p :=
    (retA.keeps_local (by decide) .accumulator (by decide) p h).trans (congrArg (fun m : Memory => m.cells p) memAFront)
  have aTwice := point_agree (local_valid (stack_valid inv) .accumulator) rfl accCells
  have aTwiceReduced := Reduced.congr (local_valid (stack_valid inv) .accumulator) rfl accCells reducedD
  have regsA (r : Reg) (important : r = 9#5 ∨ r = 18#5 ∨ r = 19#5) : a.reg r = s.reg r :=
    (add_preserves retD.pc retA r important).trans (double_preserves pc retD r important)
  have idxA := (regsA 19 (Or.inr (Or.inr rfl))).trans idx
  have scalarA := (regsA 18 (Or.inr (Or.inl rfl))).trans before.scalar
  have outerDA (p : Addr) (away : ¬(stack inv.cpu).Contains p) : a.mem.cells p = s.mem.cells p :=
    (outerA p away).trans (outerD p away)
  have pathDA := pathD.append pathA
  have readA : Readable a.mem (scalar inv.cpu) :=
    ⟨before.scalarRead.extent, before.scalarRead.aligned,
      fun p h => Replay.read_byte pathDA (before.scalarRead.bytes p h)⟩
  obtain ⟨mask, maskRun⟩ := execute_mask retA.pc memA i idxA scalarA
    (fun p h => (outerDA p (fun b => inv.stackScalar p ⟨b,h⟩)).trans
      (before.outer p (fun b => inv.stackScalar p ⟨b,h⟩))) readA
  generalize hm : execute maskCode a = m at mask maskRun
  let bit := (scalarAt inv.cpu).testBit i.val
  have memM := memA.keep maskRun (fun x _ => congrArg (fun memory : Memory => memory.cells x) mask.memory)
  have spM : m.reg 2 = coreSP inv.cpu := (mask.retained 2 (by decide) (by decide)).trans retA.stack
  have selectRun := selection_replay mask.control memM spM 12 (by decide)
  have selectView := selection_prefix mask.control 12 (by decide)
  generalize hp : pickedAt m 12 = p at selectRun selectView
  have selectedFrame (q : Addr) (h : ¬(localRegion inv.cpu .accumulator).Contains q) :
      p.mem.cells q = a.mem.cells q :=
    ((hp ▸ selection_frame mask.control (local_valid (stack_valid inv) _) rfl
      ((accumulator_base _).trans spM.symm) q h) : p.mem.cells q = m.mem.cells q).trans (congrArg (fun mem : Memory => mem.cells q) mask.memory)
  have outerMP (q : Addr) (h : ¬(stack inv.cpu).Contains q) : p.mem.cells q = m.mem.cells q :=
    hp ▸ selection_frame mask.control (local_valid (stack_valid inv) _) rfl ((accumulator_base _).trans spM.symm)
      q (fun hq => h (local_inside (stack_valid inv) _ q hq))
  have memP := memM.keep selectRun outerMP
  have pcP : p.pc = base + 0xee#64 := selectView.pc
  have regP (r : Reg) (d5 : r ≠ 5#5) (d6 : r ≠ 6#5) (d7 : r ≠ 7#5)
      (d28 : r ≠ 28#5) (d29 : r ≠ 29#5) (d30 : r ≠ 30#5) : p.reg r = a.reg r :=
    (selectView.retained r d6 d7 d28 d29 d30).trans (mask.retained r d5 d6)
  have idxP := (regP 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans idxA
  have latchRun : Replay (familyAt base) p (observations roundLatchCode p) (execute roundLatchCode p) :=
    fragment_replay round_latch_decodes pcP memP.loaded (memP.code_grants .wrapper) ⟨rfl,rfl,trivial⟩
  have latch := round_latch_effect p i pcP idxP
  generalize execute roundLatchCode p = t at latchRun latch
  have memT : t.mem = p.mem := by rw [latch]; rfl
  have memReady := memP.keep latchRun (fun q _ => congrArg (fun m : Memory => m.cells q) memT)
  have pcT : t.pc = roundPC base i.val := by
    rw [show t = _ from latch, roundPC]
    by_cases h : i.val = 0
    · simp [h]
    · have more : 0 < i.val := by omega
      simp [h, more]
  have rT (r : Reg) (other : r ≠ 19#5) : t.reg r = p.reg r := by
    rw [show t = _ from latch]
    change ((p.put 19 (p.reg 19 - 1#64)).reg r) = _
    by_cases z : r = 0
    · subst r
      rfl
    · rw [Crypto.RISCV64.reg_put, if_neg z, if_neg (show r ≠ 19 from other)]
  have spT := (rT 2 (by decide)).trans ((regP 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans retA.stack)
  have outT := (rT 9 (by decide)).trans ((regP 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((regsA 9 (Or.inl rfl)).trans before.output))
  have scT := (rT 18 (by decide)).trans ((regP 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans scalarA)
  have idxT : t.reg 19 = BitVec.ofNat 64 i.val - 1#64 := by
    rw [show t = _ from latch]
    change (p.put 19 (p.reg 19 - 1#64)).reg 19 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (19 : Reg) ≠ 0), if_pos rfl, idxP]
  have candidateBase : (localRegion inv.cpu .candidate).base = m.reg 2 + 96#64 := by
    rw [local_base, spM]
    rfl
  have accBase : (localRegion inv.cpu .accumulator).base = m.reg 2 :=
    (accumulator_base _).trans spM.symm
  have reduced : Reduced t.mem (localRegion inv.cpu .accumulator).base := by
    rw [memT, ← hp, accBase]
    apply picked_reduced mask.control
    · rw [← accBase, show m.mem = _ from mask.memory]
      exact aTwiceReduced
    · rw [← candidateBase, show m.mem = _ from mask.memory]
      exact reducedA
  have rep : pointAt t.mem (localRegion inv.cpu .accumulator).base =
      if bit then pointAt a.mem (localRegion inv.cpu .candidate).base else pointAt d.mem (localRegion inv.cpu .accumulator).base := by
    rw [memT, ← hp, accBase, picked_point mask.control, ← candidateBase, ← accBase, show m.mem = _ from mask.memory, aTwice]
  rw [memAFront, dBasePoint] at lawA
  have accu := Accumulates.step before.accumulatorPoint lawD lawA bit
  rw [show 2 * (scalarAt inv.cpu / 2 ^ (i.val + 1)) + bit.toNat = scalarAt inv.cpu / 2 ^ i.val from scalar_prefix_step _ _] at accu
  have baseKeep (q : Addr) (h : (localRegion inv.cpu .base).Contains q) : t.mem.cells q = s.mem.cells q := by
    rw [memT]
    exact (selectedFrame q (fun b => local_apart inv .accumulator .base (by decide) q ⟨b,h⟩)).trans
      ((retA.keeps_local (by decide) .base (by decide) q h).trans
        ((congrArg (fun mem : Memory => mem.cells q) memAFront).trans (dBaseCells q h)))
  have keepPlatform (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = inv.cpu.reg r := by
    have da : r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 := by rcases h with v | v <;> rw [v] <;> decide
    have dm : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5 ∧ r ≠ 19#5 := by
      rcases h with v | v <;> rw [v] <;> decide
    exact (rT r dm.2.2.2.2.2.2).trans
      ((regP r dm.1 dm.2.1 dm.2.2.1 dm.2.2.2.1 dm.2.2.2.2.1 dm.2.2.2.2.2.1).trans
        ((retA.platform r h).trans ((add_front_reg retD.pc r da).trans
          ((retD.platform r h).trans ((double_front_reg pc r ⟨da.1, da.2.1, da.2.2.1⟩).trans (before.platform r h))))))
  have path := ((pathDA.append maskRun).append selectRun).append latchRun
  have scalarR : Readable t.mem (scalar inv.cpu) :=
    ⟨before.scalarRead.extent, before.scalarRead.aligned, fun q h => Replay.read_byte path (before.scalarRead.bytes q h)⟩
  have outputW : Writable t.mem (destination inv.cpu) :=
    ⟨before.outputWrite.extent, before.outputWrite.aligned, fun q h => Replay.write_byte path (before.outputWrite.bytes q h)⟩
  refine ⟨_, t, path, ?_, ⟨pcT,spT,outT,scT,idxT,memReady,scalarR,outputW,reduced,?_,
    Reduced.congr (local_valid (stack_valid inv) _) rfl baseKeep before.baseReduced,
    (point_agree (local_valid (stack_valid inv) _) rfl baseKeep).trans before.basePoint,
    keepPlatform, ?_, ?_⟩, ?_⟩
  · simp only [List.length_append, length_observations, length_picked, countA,countD, iterationCount]
    change 3 + _ + (4 + _) + 8 + 120 + 2 = _
    omega
  · rw [rep]
    exact accu
  · intro q h
    rw [memT]
    exact (selectedFrame q (fun b => local_apart_spill inv .accumulator q ⟨b,h⟩)).trans
      ((retA.keeps_spill (by decide) q h).trans ((congrArg (fun m : Memory => m.cells q) memAFront).trans
        ((retD.keeps_spill (by decide) q h).trans
          ((congrArg (fun m : Memory => m.cells q) memDFront).trans (before.saved q h)))))
  · intro q h
    rw [memT]
    exact (selectedFrame q (fun b => h (local_inside (stack_valid inv) _ q b))).trans
      ((outerDA q h).trans (before.outer q h))
  · refine ⟨⟨d,a,readyD,readyA,retD.pc,retD.stack,retA.pc,idxA,scalarA,?_⟩⟩
    dsimp only
    rw [hm, hp]
    exact ⟨mask.control,spM,pcP,idxP,by simp only [List.append_assoc]⟩

end Discv5.Imported.Secp256k1PointMul.RISCV64
