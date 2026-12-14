import ImportedProofs.Discv5ENRDecode.ARM64FrameAccess
import Proofs.P256PointLoad.ARMField
import Proofs.AES128CTR.ARM64Registers

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode)
open Crypto.AES128CTR.ARM64 (preservesRegisters instruction_register_frame)

private def argumentRegisters (i : Nat) : Bool := decide (i < 4)

def fieldOperandBytes (f : FieldOp) (r : BitVec 5) : Nat :=
  if r = 3#5 then match f with | .mul => 40 | .add | .sub => 32 else 32

private def readArgument (f : FieldOp) (r : BitVec 5) (off : BitVec 64) (bytes : Nat) : Bool :=
  decide (0 < r.toNat ∧ r.toNat < 4 ∧ off.toNat + bytes ≤ fieldOperandBytes f r)

private def readShape (f : FieldOp) : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset (.gpr r) off) => readArgument f r off 8
  | .ldp .W64 false _ _ (.Offset (.gpr r) off) => readArgument f r off 16
  | op => wrapperNoRead op || (match op with
    | .addSubCarry .. | .condSelect .. | .dataProc3 .. => true
    | _ => false)

private def writeShape : Instr → Option (List (BitVec 64))
  | .stp .W64 _ _ (.Offset (.gpr r) off) =>
      if r = 0#5 then some (keccakFrameSpan off 8 ++ keccakFrameSpan (off + 8#64) 8) else none
  | .str .. | .stp .. => none
  | _ => some []

private theorem fieldReadChecked (op : FieldOp) :
    (fieldCode op).all (preservesRegisters argumentRegisters) = true ∧
    (fieldCode op).all (readShape op) = true := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 14000000 in
  cases op <;> decide +kernel

private theorem fieldWriteChecked (op : FieldOp) :
    (fieldCode op).all (fun i => (writeShape i).isSome) = true ∧
    ((fieldCode op).flatMap fun i => (writeShape i).getD []) = keccakFrameSpan 0 32 := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 14000000 in
  cases op <;> decide +kernel

private theorem blockOffset {f : FieldOp} {r : BitVec 5} {off : BitVec 64} {bytes : Nat}
    (ok : readArgument f r off bytes = true) :
    0 < r.toNat ∧ r.toNat < 4 ∧ off.toNat + bytes ≤ fieldOperandBytes f r := by
  simpa [readArgument] using ok

set_option linter.unusedSimpArgs false in
private theorem fieldReadProjected {f : FieldOp} {op : Instr} (allowed : readShape f op = true) (s : State) :
    ∀ a ∈ (observationAccesses (instructionObservation op s)).reads,
      ∃ (r : BitVec 5) (i : Nat), 0 < r.toNat ∧ r.toNat < 4 ∧ i < fieldOperandBytes f r ∧
        a = s.readReg64 (.gpr r) + BitVec.ofNat 64 i := by
  intro a taken
  have alignWord (r : BitVec 5) (off : BitVec 64) (j : Nat) :
      s.readReg64 (.gpr r) + off + BitVec.ofNat 64 j =
        s.readReg64 (.gpr r) + BitVec.ofNat 64 (off.toNat + j) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc]
    simp
  cases op <;> try simp only [readShape, wrapperNoRead, Bool.or_false, Bool.false_eq_true] at allowed
  case ldr w z signed dst mode =>
    cases w <;> cases z <;> cases signed <;> cases mode <;>
      try simp only [readShape, wrapperNoRead, Bool.or_false, Bool.false_eq_true] at allowed
    rename_i r off
    cases r <;> try simp only [readShape, wrapperNoRead, Bool.or_false, Bool.false_eq_true] at allowed
    rename_i reg
    obtain ⟨positive, argument, fit⟩ := blockOffset (bytes := 8) allowed
    change a ∈ (List.range 8).map (fun k => s.readReg64 (.gpr reg) + off + BitVec.ofNat 64 k) at taken
    obtain ⟨j, bound, rfl⟩ := List.mem_map.mp taken
    have small := List.mem_range.mp bound
    exact ⟨reg, off.toNat + j, positive, argument, by omega, alignWord reg off j⟩
  case ldp w signed lo hi mode =>
    cases w <;> cases signed <;> cases mode <;>
      try simp only [readShape, wrapperNoRead, Bool.or_false, Bool.false_eq_true] at allowed
    rename_i r off
    cases r <;> try simp only [readShape, wrapperNoRead, Bool.or_false, Bool.false_eq_true] at allowed
    rename_i reg
    obtain ⟨positive, argument, fit⟩ := blockOffset (bytes := 16) allowed
    change a ∈ ((List.range 8).map (fun k => s.readReg64 (.gpr reg) + off + BitVec.ofNat 64 k) ++
      (List.range 8).map (fun k => s.readReg64 (.gpr reg) + off + 8#64 + BitVec.ofNat 64 k)) at taken
    rcases List.mem_append.mp taken with lower | higher
    · obtain ⟨j, bound, rfl⟩ := List.mem_map.mp lower
      have small := List.mem_range.mp bound
      exact ⟨reg, off.toNat + j, positive, argument, by omega, alignWord reg off j⟩
    · obtain ⟨j, bound, rfl⟩ := List.mem_map.mp higher
      have small := List.mem_range.mp bound
      refine ⟨reg, off.toNat + (8 + j), positive, argument, by omega, ?_⟩
      rw [BitVec.add_assoc (s.readReg64 (.gpr reg) + off), ← BitVec.ofNat_add]
      exact alignWord reg off (8 + j)

  all_goals exact nomatch taken

set_option linter.unusedSimpArgs false in
private theorem fieldWriteProjected {op : Instr} {offsets : List (BitVec 64)}
    (shape : writeShape op = some offsets) (s : State) :
    (observationAccesses (instructionObservation op s)).writes = offsets.map (s.readReg64 .x0 + ·) := by
  cases op <;> try simp only [writeShape, Option.some.injEq] at shape
  all_goals try contradiction
  all_goals try solve | subst offsets; rfl
  case stp w left right adr =>
    cases w <;> cases adr <;> try simp [writeShape] at shape
    rename_i r off
    cases r <;> try simp [writeShape] at shape
    rename_i index
    obtain ⟨rfl, rfl⟩ := shape
    simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
      keccakFrameSpan, accessBytes, List.map_append, List.map_map, BitVec.add_assoc]
    rfl

private theorem fieldTrace {f : FieldOp} {ops : List Instr} (s : State)
    (keep : ops.all (preservesRegisters argumentRegisters) = true)
    (allowed : ops.all (readShape f) = true)
    (writes : ops.all (fun i => (writeShape i).isSome) = true) :
    (∀ e ∈ decodedEvents ops s, ∀ a ∈ (observationAccesses e).reads,
      ∃ (r : BitVec 5) (i : Nat), 0 < r.toNat ∧ r.toNat < 4 ∧ i < fieldOperandBytes f r ∧
        a = s.readReg64 (.gpr r) + BitVec.ofNat 64 i) ∧
    ((decodedEvents ops s).flatMap fun e => (observationAccesses e).writes) =
      (ops.flatMap fun i => (writeShape i).getD []).map (s.readReg64 .x0 + ·) := by
  induction ops generalizing s with
  | nil => exact ⟨by simp [decodedEvents], rfl⟩
  | cons op ops ih =>
      simp only [List.all_cons, Bool.and_eq_true] at keep allowed writes
      let next := execInstWithSvc noSyscalls op s
      obtain ⟨loads, stores⟩ := ih next keep.2 allowed.2 writes.2
      have stable (r : BitVec 5) (arg : r.toNat < 4) : next.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
        (instruction_register_frame argumentRegisters s op keep.1).regs r (by simpa [argumentRegisters] using arg)
      refine ⟨?_, ?_⟩
      · intro event member a read
        rcases List.mem_cons.mp member with rfl | later
        · exact fieldReadProjected allowed.1 s a read
        · obtain ⟨r, i, positive, arg, small, addr⟩ := loads _ later a read
          exact ⟨r, i, positive, arg, small, addr.trans (congrArg (· + BitVec.ofNat 64 i) (stable r arg))⟩
      · cases found : writeShape op with
        | none => simp [found] at writes
        | some offsets =>
          change (observationAccesses (instructionObservation op s)).writes ++
            ((decodedEvents ops next).flatMap fun e => (observationAccesses e).writes) = _
          simp only [stores, fieldWriteProjected found, show next.readReg64 .x0 = s.readReg64 .x0 from
            stable 0#5 (by decide), List.flatMap_cons, found, Option.getD_some, List.map_append]

/-- The field leaves read only from their original operand registers. Each
of the 32 result bytes is covered by the returned instruction observations. -/
theorem fieldLeafAccess (f : FieldOp) (s : State) :
    (∀ e ∈ decodedEvents (fieldCode f) s, ∀ a ∈ (observationAccesses e).reads,
      ∃ (r : BitVec 5) (i : Nat), 0 < r.toNat ∧ r.toNat < 4 ∧ i < fieldOperandBytes f r ∧
        a = s.readReg64 (.gpr r) + BitVec.ofNat 64 i) ∧
    ((decodedEvents (fieldCode f) s).flatMap fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map (s.readReg64 .x0 + ·) := by
  have read := fieldReadChecked f
  have write := fieldWriteChecked f
  have projected := fieldTrace s read.1 read.2 write.1
  exact ⟨projected.1, projected.2.trans (congrArg (List.map (s.readReg64 .x0 + ·)) write.2)⟩

theorem fieldLeafReady (operation : FieldOp) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (operands : ∀ (r : BitVec 5) (i : Nat), 0 < r.toNat → r.toNat < 4 →
      i < fieldOperandBytes operation r →
        paint (s.readReg64 (.gpr r) + BitVec.ofNat 64 i) = true →
        known (s.readReg64 (.gpr r) + BitVec.ofNat 64 i)) :
    ReplayReady paint known ((decodedEvents (fieldCode operation) s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents (fieldCode operation) s).map observationAccesses)
      (s.readReg64 .x0 + BitVec.ofNat 64 i) := by
  obtain ⟨loads, stores⟩ := fieldLeafAccess operation s
  constructor
  · apply keccakReadyWithReads
    intro e included a read marked
    obtain ⟨r, i, positive, arg, inside, rfl⟩ := loads e included a read
    exact operands r i positive arg inside marked
  · intro i valid
    apply replayWritten_iff.mpr
    have seen : s.readReg64 .x0 + BitVec.ofNat 64 i ∈
        (decodedEvents (fieldCode operation) s).flatMap (fun e => (observationAccesses e).writes) := by
      rw [stores]
      exact List.mem_map.mpr ⟨0#64 + BitVec.ofNat 64 i, List.mem_map_of_mem (List.mem_range.mpr valid),
        by rw [BitVec.zero_add]⟩
    obtain ⟨event, member, stored⟩ := List.mem_flatMap.mp seen
    exact .inr ⟨observationAccesses event, List.mem_map_of_mem member, stored⟩


end Discv5.ENRDecode.ARM64
