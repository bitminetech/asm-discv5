import ImportedProofs.Discv5ENRDecode.ARM64PowAccess
import ImportedProofs.Secp256k1LiftX.ARM64.CheckPath

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode)
open Discv5.Imported.Secp256k1LiftX.ARM64

theorem liftCallNoReads (site : Call) (s : State) :
    ∀ e ∈ site.headEvents s, (observationAccesses e).reads = [] := by
  intro e inside
  rcases List.mem_append.mp inside with setup | branch
  · apply wrapperNoRead_events (ops := site.setup) _ s e setup
    cases site <;> decide +kernel
  · obtain rfl := List.mem_singleton.mp branch
    exact wrapperNoRead_instruction (op := site.op) (by cases site <;> decide +kernel) _

theorem liftFieldReady (site : Call) (op : FieldOp) {initial s : State}
    (pc : s.pc = initial.pc + BitVec.ofNat 64 (site.offset - 16))
    (registers : WorkingRegisters initial s)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (lhs : availableSpan paint known (site.slots.2.1.region initial).base 32)
    (rhs : availableSpan paint known (site.slots.2.2.region initial).base 32)
    (modulus : availableSpan paint known (LimbSlot.prime.region initial).base (fieldOperandBytes op 3#5)) :
    ReplayReady paint known ((site.fieldEvents op s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((site.fieldEvents op s).map observationAccesses)
      ((site.slots.1.region initial).base + BitVec.ofNat 64 i) := by
  have entered := site.entered s initial.pc pc
  have args := site.uses_slots pc registers
  have ready := fieldLeafReady op (site.enteredState s) paint
    (replayWritten known ((site.headEvents s).map observationAccesses)) (by
      intro r i pos arg small marked
      have hn : r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 := by omega
      rcases hn with h | h | h
      · obtain rfl : r = 1#5 := BitVec.eq_of_toNat_eq h
        change paint ((site.enteredState s).readReg64 .x1 + BitVec.ofNat 64 i) = true at marked
        change replayWritten known _ ((site.enteredState s).readReg64 .x1 + BitVec.ofNat 64 i)
        rw [entered.x1, args] at marked ⊢
        exact availableSpan_after lhs _ i (by simpa [fieldOperandBytes] using small) marked
      · obtain rfl : r = 2#5 := BitVec.eq_of_toNat_eq h
        change paint ((site.enteredState s).readReg64 .x2 + BitVec.ofNat 64 i) = true at marked
        change replayWritten known _ ((site.enteredState s).readReg64 .x2 + BitVec.ofNat 64 i)
        rw [entered.x2, args] at marked ⊢
        exact availableSpan_after rhs _ i (by simpa [fieldOperandBytes] using small) marked
      · obtain rfl : r = 3#5 := BitVec.eq_of_toNat_eq h
        change paint ((site.enteredState s).readReg64 .x3 + BitVec.ofNat 64 i) = true at marked
        change replayWritten known _ ((site.enteredState s).readReg64 .x3 + BitVec.ofNat 64 i)
        rw [entered.x3, registers.table] at marked ⊢
        exact availableSpan_after modulus _ i small marked)
  unfold Call.fieldEvents
  rw [List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨keccakReadyNoReads (liftCallNoReads site s), ready.1⟩, ?_⟩
  intro i small
  have published := ready.2 i small
  rw [entered.x0, args] at published
  exact published

private theorem cpuRegEq {s t : State} (cpu : CPUProjection s = CPUProjection t) (r : Reg) :
    s.readReg64 r = t.readReg64 r := by
  have eq := congrArg (fun u : State => u.readReg64 r) cpu
  cases r <;> exact eq

theorem liftPowerReady {initial s : State}
    (pc : s.pc = initial.pc + BitVec.ofNat 64 (Call.squareRoot.offset - 16))
    (registers : WorkingRegisters initial s) (power : Crypto.P256.ModPow.ARM64.Invocation (powAddress initial.pc))
    (cpu : CPUProjection power.cpu = CPUProjection (powerEntry s))
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (radicand : availableSpan paint known (LimbSlot.radicand.region initial).base 32)
    (exp : availableSpan paint known (LimbSlot.exponent.region initial).base 32)
    (table : availableSpan paint known (LimbSlot.prime.region initial).base 72) :
    ReplayReady paint known ((Call.squareRoot.headEvents s ++ power.trace).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((Call.squareRoot.headEvents s ++ power.trace).map observationAccesses)
      ((LimbSlot.candidate.region initial).base + BitVec.ofNat 64 i) := by
  have entered := Call.squareRoot.entered s initial.pc pc
  have args := Call.squareRoot.uses_slots pc registers
  let head := Call.squareRoot.headEvents s
  let afterHead := replayWritten known (head.map observationAccesses)
  have input : availableSpan paint afterHead (power.cpu.readReg64 .x1) 32 := by
    rw [cpuRegEq cpu .x1, powerEntry, entered.x1, args]
    exact availableSpan_after radicand _
  have exponent : availableSpan paint afterHead (power.cpu.readReg64 .x2) 32 := by
    rw [cpuRegEq cpu .x2, powerEntry, entered.x2, args]
    exact availableSpan_after exp _
  have constants : availableSpan paint afterHead (power.cpu.readReg64 .x3) 72 := by
    rw [cpuRegEq cpu .x3, powerEntry, entered.x3, registers.table]
    exact availableSpan_after table _
  obtain ⟨ready, write⟩ := powInvocationReady power paint afterHead input exponent constants
  rw [List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨keccakReadyNoReads (liftCallNoReads .squareRoot s), ready⟩, ?_⟩
  intro i small
  have published := write i small
  rw [cpuRegEq cpu .x0, powerEntry, entered.x0, args] at published
  exact published

attribute [local irreducible] Call.fieldReturned Call.fieldEvents

theorem liftRadicandReady {initial s : State} (stages : RadicandStages initial s)
    (pc : s.pc = initial.pc + BitVec.ofNat 64 (Call.encodeX.offset - 16))
    (regs : WorkingRegisters initial s) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (raw : availableSpan paint known (LimbSlot.rawX.region initial).base 32)
    (r2 : availableSpan paint known (LimbSlot.montgomeryR2.region initial).base 32)
    (seven : availableSpan paint known (LimbSlot.montgomerySeven.region initial).base 32)
    (table : availableSpan paint known (LimbSlot.prime.region initial).base 40) :
    ReplayReady paint known ((radicandEvents s).map observationAccesses) ∧
    (∀ i < 32, replayWritten known ((radicandEvents s).map observationAccesses)
      ((LimbSlot.pointX.region initial).base + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, replayWritten known ((radicandEvents s).map observationAccesses)
      ((LimbSlot.radicand.region initial).base + BitVec.ofNat 64 i)) := by
  let a := Call.encodeX.fieldEvents .mul s
  let s₁ := Call.encodeX.fieldReturned .mul s
  let b := Call.squareX.fieldEvents .mul s₁
  let s₂ := Call.squareX.fieldReturned .mul s₁
  let c := Call.cubeX.fieldEvents .mul s₂
  let s₃ := Call.cubeX.fieldReturned .mul s₂
  let d := Call.addSeven.fieldEvents .add s₃
  let afterA := replayWritten known (a.map observationAccesses)
  let afterB := replayWritten known ((a ++ b).map observationAccesses)
  let afterC := replayWritten known ((a ++ b ++ c).map observationAccesses)
  have first := liftFieldReady .encodeX .mul pc regs paint known raw r2 table
  have x : availableSpan paint afterA (LimbSlot.pointX.region initial).base 32 :=
    fun i small _ => first.2 i small
  have second := liftFieldReady .squareX .mul
    (show s₁.pc = initial.pc + BitVec.ofNat 64 (Call.squareX.offset - 16) from stages.encoded.pc)
    stages.encoded.resource.registers paint afterA x x (availableSpan_after table _)
  have square : availableSpan paint afterB (LimbSlot.radicand.region initial).base 32 := by
    intro i small _
    change replayWritten known ((a ++ b).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact second.2 i small
  have xAfterB : availableSpan paint afterB (LimbSlot.pointX.region initial).base 32 := by
    intro i small marked
    exact knownFromEarlier (fun e member => List.mem_append_left b member) (x i small marked)
  have third := liftFieldReady .cubeX .mul
    (show s₂.pc = initial.pc + BitVec.ofNat 64 (Call.cubeX.offset - 16) from stages.squared.pc)
    stages.squared.resource.registers paint afterB square xAfterB (availableSpan_after table _)
  have cube : availableSpan paint afterC (LimbSlot.radicand.region initial).base 32 := by
    intro i small _
    change replayWritten known ((a ++ b ++ c).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact third.2 i small
  have addTable : availableSpan paint afterC (LimbSlot.prime.region initial).base 32 :=
    fun i small => availableSpan_after table _ i (by omega)
  have fourth := liftFieldReady .addSeven .add
    (show s₃.pc = initial.pc + BitVec.ofNat 64 (Call.addSeven.offset - 16) from stages.cubed.pc)
    stages.cubed.resource.registers paint afterC cube (availableSpan_after seven _) addTable
  change ReplayReady paint known ((a ++ b ++ c ++ d).map observationAccesses) ∧ _
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, fourth.1⟩
    rw [List.map_append, replayReady_append]
    refine ⟨?_, third.1⟩
    rw [List.map_append, replayReady_append]
    exact ⟨first.1, second.1⟩
  constructor
  · intro i small
    apply knownFromEarlier
      (all := a ++ b ++ c ++ d)
      (fun e member => List.mem_append_left d (List.mem_append_left c (List.mem_append_left b member)))
    exact first.2 i small
  · intro i small
    change replayWritten known ((a ++ b ++ c ++ d).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact fourth.2 i small

end Discv5.ENRDecode.ARM64
