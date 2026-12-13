import ImportedProofs.Secp256k1PointMul.X86_64.Round

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Secp256k1PointDouble (Valid montgomeryPoint prime)
open Secp256k1PointAdd (affine)

def instructionCount : Nat := 51 + 256 * iterationCount + 32

def capturedAt (s : Cpu) : Cpu := execute captureCode (execute openCode s)

def entryEvents (s : Cpu) : List Event :=
  wrapperEvents openCode s ++ wrapperEvents captureCode (execute openCode s) ++ initializeEvents (capturedAt s)

private theorem captured_frame {base : Val} (inv : Invocation base) {t : Cpu}
    (captured : Captured inv t) (p : Val) (hp : ¬(stack inv.cpu).Contains p) :
    t.mem.read p = inv.cpu.mem.read p := by
  rw [captured.frame p (fun h => hp (local_inside inv.stackValid .base p h))]
  rw [← frame_saved_memory .entry inv.cpu]
  apply frame_saved_outside
  have outside := caller_outside_delta (spill inv.cpu) (spill_valid inv.stackValid) p
    (fun hs => hp (spill_inside inv.stackValid p hs))
  rw [spill_base] at outside
  exact outside

set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem start_rounds {base : Val} (inv : Invocation base) :
    ∃ t, LinkedReplay (familyAt base) inv.authority inv.cpu (entryEvents inv.cpu) t ∧
      (entryEvents inv.cpu).length = 51 ∧ RoundState inv t 256 := by
  obtain ⟨entered, captured⟩ := capture_call inv
  let s := capturedAt inv.cpu
  obtain ⟨init, ready⟩ := initialize_accumulator inv captured
  let t := initialized s
  have initFrame (p : Val) (hp : ¬(stack inv.cpu).Contains p) :
      t.mem.read p = inv.cpu.mem.read p :=
    (ready.frame p (fun h => hp (local_inside inv.stackValid .accumulator p h))).trans
      (captured_frame inv captured p hp)
  have spills (p : Val) (hp : (spill inv.cpu).Contains p) :
      t.mem.read p = (pushedMemory inv.cpu 6).read p :=
    (ready.frame p (fun h => spill_disjoint_local inv.stackValid .accumulator p ⟨h,hp⟩)).trans
      (captured.frame p (fun h => spill_disjoint_local inv.stackValid .base p ⟨h,hp⟩))
  have baseFrame (p : Val) (hp : (localRegion inv.cpu .base).Contains p) :
      t.mem.read p = s.mem.read p :=
    ready.frame p (fun h => local_disjoint inv.stackValid (by decide : Local.accumulator ≠ .base) p ⟨h,hp⟩)
  have srcValues := captured.values
  have sx : ValueAt s.mem (localRegion inv.cpu .base).base = ValueAt inv.cpu.mem (source inv.cpu).base := by
    have h := srcValues 0
    change ValueAt s.mem ((localRegion inv.cpu .base).base+0#64) =
      ValueAt inv.cpu.mem ((source inv.cpu).base+0#64) at h
    rwa [BitVec.add_zero, BitVec.add_zero] at h
  have sy : ValueAt s.mem ((localRegion inv.cpu .base).base+32#64) =
      ValueAt inv.cpu.mem ((source inv.cpu).base+32#64) := srcValues 1
  have sz : ValueAt s.mem ((localRegion inv.cpu .base).base+64#64) =
      ValueAt inv.cpu.mem ((source inv.cpu).base+64#64) := srcValues 2
  have srcRed : Reduced s.mem (localRegion inv.cpu .base).base :=
    ⟨sx.symm ▸ inv.reduced.x, sy.symm ▸ inv.reduced.y, sz.symm ▸ inv.reduced.z⟩
  have srcPoint : pointAt s.mem (localRegion inv.cpu .base).base =
      pointAt inv.cpu.mem (source inv.cpu).base := by
    change montgomeryPoint (ValueAt s.mem _) (ValueAt s.mem (_ + 32#64)) (ValueAt s.mem (_ + 64#64)) =
      montgomeryPoint (ValueAt inv.cpu.mem _) (ValueAt inv.cpu.mem (_ + 32#64)) (ValueAt inv.cpu.mem (_ + 64#64))
    rw [sx, sy, sz]
  have coordAt (i : Fin 3) : (coordinate inv.cpu i).base =
      (localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (32 * i.val) := by
    rw [coord_base, local_base]
    simp [Local.offset]
  have ax : ValueAt t.mem (localRegion inv.cpu .accumulator).base = 0 := by
    have value := ready.values 0
    rw [coordAt] at value
    change ValueAt t.mem ((localRegion inv.cpu .accumulator).base+0#64) = 0 at value
    rwa [BitVec.add_zero] at value
  have ay : ValueAt t.mem ((localRegion inv.cpu .accumulator).base+32#64) = 0x1000003d1 := by
    have value := ready.values 1
    rw [coordAt] at value
    exact value
  have az : ValueAt t.mem ((localRegion inv.cpu .accumulator).base+64#64) = 0 := by
    have value := ready.values 2
    rw [coordAt] at value
    exact value
  have accReduced : Reduced t.mem (localRegion inv.cpu .accumulator).base :=
    ⟨ax.symm ▸ (by decide +kernel : 0 < prime), ay.symm ▸ (by decide +kernel : 0x1000003d1 < prime),
      az.symm ▸ (by decide +kernel : 0 < prime)⟩
  have accInitial : pointAt t.mem (localRegion inv.cpu .accumulator).base = infinity := by
    change montgomeryPoint (ValueAt t.mem _) (ValueAt t.mem (_ + 32#64)) (ValueAt t.mem (_ + 64#64)) = _
    rw [ax,ay,az,infinity_representation]
  have emptyPrefix : scalarAt inv.cpu / 2^256 = 0 := Nat.div_eq_of_lt (scalarAt_bound inv.cpu)
  refine ⟨t, entered.append init, ?_, ⟨ready.pc, ready.live, ready.rsp, ready.output, ready.scalar,
    Or.inl ready.counter, ready.shared, initFrame, spills,
    reduced_equal (local_valid inv.stackValid .base) rfl baseFrame srcRed,
    (point_equal (local_valid inv.stackValid .base) rfl baseFrame).trans srcPoint, accReduced, ?_⟩⟩
  · simp only [entryEvents, initializeEvents, List.length_append, wrapperEvents_length]
    decide +kernel
  · rw [emptyPrefix, accInitial]
    exact Accumulates.initial _

inductive LoopTrace {base : Val} (inv : Invocation base) : Nat → Cpu → List Event → Cpu → Prop where
  | done {s : Cpu} : LoopTrace inv 0 s [] s
  | next {n : Nat} {s t u : Cpu} {head tail : List Event} (hn : n < 256) (state : RoundState inv s (n + 1))
      (current : RoundTrace inv s ⟨n, hn⟩ head) (rest : LoopTrace inv n t tail u) :
      LoopTrace inv (n + 1) s (head ++ tail) u

theorem execute_rounds {base : Val} (inv : Invocation base) (remaining : Nat) (bound : remaining ≤ 256)
    {s : Cpu} (state : RoundState inv s remaining) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority s events t ∧ events.length = remaining * iterationCount ∧ RoundState inv t 0 ∧ LoopTrace inv remaining s events t := by
  induction remaining generalizing s with
  | zero => exact ⟨[], s, .nil _, rfl, state, .done⟩
  | succ n ih =>
    let index : Fin 256 := ⟨n, by omega⟩
    obtain ⟨head, t, front, num, mid, current⟩ := run_round inv index state
    obtain ⟨tail, u, rest, later, final, history⟩ := ih (by omega) mid
    refine ⟨head ++ tail, u, front.append rest, ?_, final, .next index.isLt state current history⟩
    rw [List.length_append, num, later, Nat.succ_mul, Nat.add_comm]

structure CallableResult {base : Val} (inv : Invocation base) (t : Cpu) : Prop where
  returned : ReturnedToCaller inv.cpu t
  frame : ∀ p, ¬(stack inv.cpu).Contains p → ¬(destination inv.cpu).Contains p →
    t.mem.read p = inv.cpu.mem.read p
  reduced : Reduced t.mem (destination inv.cpu).base
  output : Valid (pointAt t.mem (destination inv.cpu).base)
  scalarMul : affine (pointAt t.mem (destination inv.cpu).base) =
    Discv5.Imported.Secp256k1PointMul.scalarMul (affine (pointAt inv.cpu.mem (source inv.cpu).base)) (scalarAt inv.cpu)

structure CallableTrace {base : Val} (inv : Invocation base) (events : List Event) : Prop where
  phases : ∃ start finish loop, LoopTrace inv 256 start loop finish ∧ RoundState inv finish 0 ∧
    Published inv finish (publishedAt finish) ∧
    events = entryEvents inv.cpu ++ loop ++ wrapperEvents publish finish ++ wrapperEvents unwind (publishedAt finish)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem callable {base : Val} (inv : Invocation base) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority inv.cpu events t ∧ events.length = instructionCount ∧ CallableResult inv t ∧ CallableTrace inv events := by
  obtain ⟨start, a, num, ready⟩ := start_rounds inv
  obtain ⟨loop, finish, b, loops, done, trace⟩ := execute_rounds inv 256 (by decide) ready
  have state : FinishState inv finish := ⟨done.pc, done.live, done.active, done.output, done.readonly⟩
  obtain ⟨publishRun, publishedValue⟩ := published inv state (done.shared.image .wrapper)
  let pub := publishedAt finish
  obtain ⟨unwindRun, abi, finalMem⟩ := returned inv state publishedValue
    ((done.shared.progress publishRun).image .wrapper) done.saved
  let t := returnedAt pub
  have eq (i : Fin 3) :
      ValueAt t.mem ((destination inv.cpu).base + BitVec.ofNat 64 (32*i.val)) =
      ValueAt finish.mem ((localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (32*i.val)) := by
    rw [show t.mem = pub.mem from finalMem]
    exact publishedValue.values i
  have x : ValueAt t.mem (destination inv.cpu).base =
      ValueAt finish.mem (localRegion inv.cpu .accumulator).base := by
    have h := eq 0
    change ValueAt t.mem ((destination inv.cpu).base+0#64) =
      ValueAt finish.mem ((localRegion inv.cpu .accumulator).base+0#64) at h
    rwa [BitVec.add_zero, BitVec.add_zero] at h
  have y : ValueAt t.mem ((destination inv.cpu).base+32#64) =
      ValueAt finish.mem ((localRegion inv.cpu .accumulator).base+32#64) := eq 1
  have z : ValueAt t.mem ((destination inv.cpu).base+64#64) =
      ValueAt finish.mem ((localRegion inv.cpu .accumulator).base+64#64) := eq 2
  have samePoint : pointAt t.mem (destination inv.cpu).base =
      pointAt finish.mem (localRegion inv.cpu .accumulator).base := by
    change montgomeryPoint (ValueAt t.mem _) (ValueAt t.mem (_+32#64)) (ValueAt t.mem (_+64#64)) =
      montgomeryPoint (ValueAt finish.mem _) (ValueAt finish.mem (_+32#64)) (ValueAt finish.mem (_+64#64))
    rw [x,y,z]
  have result := done.accumulatorPoint
  simp only [pow_zero, Nat.div_one] at result
  refine ⟨_, t, ((a.append b).append publishRun).append unwindRun, ?_, ⟨abi, ?_,
    ⟨x.symm ▸ done.accumulatorReduced.x, y.symm ▸ done.accumulatorReduced.y,
      z.symm ▸ done.accumulatorReduced.z⟩, samePoint.symm ▸ result.1, ?_⟩,
    ⟨start, finish, loop, trace, done, publishedValue, rfl⟩⟩
  · simp only [List.length_append, num, loops, wrapperEvents_length, instructionCount]
    decide +kernel
  · intro p hs hd
    rw [show t.mem = pub.mem from finalMem]
    exact (publishedValue.frame p hd).trans (done.readonly p hs)
  · exact (congrArg affine samePoint).trans result.2

end Discv5.Imported.Secp256k1PointMul.X86_64
