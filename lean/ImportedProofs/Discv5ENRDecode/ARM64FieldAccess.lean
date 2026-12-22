import ImportedProofs.Discv5ENRDecode.ARM64FrameAccess
import Proofs.P256PointLoad.ARMField
import Proofs.AES128CTR.ARM64Registers

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode)
open Crypto.AES128CTR.ARM64 (preservesRegisters instruction_register_frame)

open Crypto.Ed25519.ScalarMul.ARM64 (reorder reordered reorder_effect returnOk)

private def dest : FieldOp → BitVec 5
  | .mul => 0
  | _ => 3

private def body : FieldOp → List Instr
  | .mul => Crypto.Ed25519.ScalarMul.ARM64.core
  | .add => (fieldCode .add).dropLast.dropLast
  | .sub => (fieldCode .sub).dropLast.dropLast

private def shuffle : FieldOp → List Instr
  | .mul => reorder
  | _ => []

private theorem decomposition (op : FieldOp) :
    fieldCode op = shuffle op ++ body op ++ returnOk := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 14000000 in
  cases op <;> decide +kernel

private def argumentRegisters (i : Nat) : Bool := decide (i < 4)

def fieldOperandBytes (f : FieldOp) (r : BitVec 5) : Nat :=
  if r = 3#5 then match f with | .mul => 40 | .add | .sub => 32 else 32

private def readArgument (f : FieldOp) (r : BitVec 5) (off : BitVec 64) (bytes : Nat) : Bool :=
  decide (r ≠ dest f ∧ r.toNat < 4 ∧ off.toNat + bytes ≤ fieldOperandBytes f r)

private def readShape (f : FieldOp) : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset (.gpr r) off) => readArgument f r off 8
  | .ldp .W64 false _ _ (.Offset (.gpr r) off) => readArgument f r off 16
  | op => wrapperNoRead op || (match op with
    | .addSubCarry .. | .condSelect .. | .dataProc3 .. => true
    | _ => false)

private def writeShape (f : FieldOp) : Instr → Option (List (BitVec 64))
  | .stp .W64 _ _ (.Offset (.gpr r) off) =>
      if r = dest f then some (keccakFrameSpan off 8 ++ keccakFrameSpan (off + 8#64) 8) else none
  | .str .. | .stp .. => none
  | _ => some []

private theorem fieldReadChecked (op : FieldOp) :
    (body op).all (preservesRegisters argumentRegisters) = true ∧
    (body op).all (readShape op) = true := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 14000000 in
  cases op <;> decide +kernel

private theorem fieldWriteChecked (op : FieldOp) :
    (body op).all (fun i => (writeShape op i).isSome) = true ∧
    ((body op).flatMap fun i => (writeShape op i).getD []) = keccakFrameSpan 0 32 := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 14000000 in
  cases op <;> decide +kernel

private theorem blockOffset {f : FieldOp} {r : BitVec 5} {off : BitVec 64} {bytes : Nat}
    (ok : readArgument f r off bytes = true) :
    r ≠ dest f ∧ r.toNat < 4 ∧ off.toNat + bytes ≤ fieldOperandBytes f r := by
  simpa [readArgument] using ok

set_option linter.unusedSimpArgs false in
private theorem fieldReadProjected {f : FieldOp} {op : Instr} (allowed : readShape f op = true) (s : State) :
    ∀ a ∈ (observationAccesses (instructionObservation op s)).reads,
      ∃ (r : BitVec 5) (i : Nat), r ≠ dest f ∧ r.toNat < 4 ∧ i < fieldOperandBytes f r ∧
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
private theorem fieldWriteProjected {f : FieldOp} {op : Instr} {offsets : List (BitVec 64)}
    (shape : writeShape f op = some offsets) (s : State) :
    (observationAccesses (instructionObservation op s)).writes = offsets.map (s.readReg64 (.gpr (dest f)) + ·) := by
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
    (writes : ops.all (fun i => (writeShape f i).isSome) = true) :
    (∀ e ∈ decodedEvents ops s, ∀ a ∈ (observationAccesses e).reads,
      ∃ (r : BitVec 5) (i : Nat), r ≠ dest f ∧ r.toNat < 4 ∧ i < fieldOperandBytes f r ∧
        a = s.readReg64 (.gpr r) + BitVec.ofNat 64 i) ∧
    ((decodedEvents ops s).flatMap fun e => (observationAccesses e).writes) =
      (ops.flatMap fun i => (writeShape f i).getD []).map (s.readReg64 (.gpr (dest f)) + ·) := by
  have dstBound : (dest f).toNat < 4 := by cases f <;> decide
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
      · cases found : writeShape f op with
        | none => simp [found] at writes
        | some offsets =>
          change (observationAccesses (instructionObservation op s)).writes ++
            ((decodedEvents ops next).flatMap fun e => (observationAccesses e).writes) = _
          simp only [stores, fieldWriteProjected found, show next.readReg64 (.gpr (dest f)) = s.readReg64 (.gpr (dest f)) from
            stable (dest f) dstBound, List.flatMap_cons, found, Option.getD_some, List.map_append]

private theorem fieldBodyAccess (f : FieldOp) (s : State) :
    (∀ e ∈ decodedEvents (body f) s, ∀ a ∈ (observationAccesses e).reads,
      ∃ (r : BitVec 5) (i : Nat), r ≠ dest f ∧ r.toNat < 4 ∧ i < fieldOperandBytes f r ∧
        a = s.readReg64 (.gpr r) + BitVec.ofNat 64 i) ∧
    ((decodedEvents (body f) s).flatMap fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map (s.readReg64 (.gpr (dest f)) + ·) := by
  have read := fieldReadChecked f
  have write := fieldWriteChecked f
  have projected := fieldTrace s read.1 read.2 write.1
  exact ⟨projected.1, projected.2.trans (congrArg (List.map (s.readReg64 (.gpr (dest f)) + ·)) write.2)⟩

def availableSpan (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (base : BitVec 64) (length : Nat) : Prop :=
  ∀ i < length, paint (base + BitVec.ofNat 64 i) = true → known (base + BitVec.ofNat 64 i)

private theorem shuffle_access (op : FieldOp) (s : State) :
    ((decodedEvents (shuffle op) s).map observationAccesses).all (fun e => e.reads.isEmpty && e.writes.isEmpty) = true := by
  cases op <;> rfl

private theorem body_ready (f : FieldOp) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (left : availableSpan paint known (s.readReg64 .x0) 32)
    (right : availableSpan paint known (s.readReg64 .x1) 32)
    (modulus : availableSpan paint known (s.readReg64 .x2) (match f with | .mul => 40 | _ => 32)) :
    let t := runDecoded (shuffle f) s
    (∀ e ∈ decodedEvents (body f) t, ∀ a ∈ (observationAccesses e).reads,
      paint a = true → known a) ∧
    ((decodedEvents (body f) t).flatMap fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map (s.readReg64 .x3 + ·) := by
  have reorderArgs := reorder_effect s
  obtain ⟨loads,stores⟩ := fieldBodyAccess f (runDecoded (shuffle f) s)
  refine ⟨?_,?_⟩
  · intro e member a read hit
    obtain ⟨r,i,ne,arg,small,rfl⟩ := loads e member a read
    cases f with
    | mul =>
      change r ≠ 0#5 at ne
      have choices : r = 1#5 ∨ r = 2#5 ∨ r = 3#5 := by bv_omega
      rcases choices with rfl | rfl | rfl
      · change paint ((reordered s).readReg64 .x1 + BitVec.ofNat 64 i) = true at hit
        change known ((reordered s).readReg64 .x1 + BitVec.ofNat 64 i)
        rw [reorderArgs.2.1] at hit ⊢
        exact left i small hit
      · change paint ((reordered s).readReg64 .x2 + BitVec.ofNat 64 i) = true at hit
        change known ((reordered s).readReg64 .x2 + BitVec.ofNat 64 i)
        rw [reorderArgs.2.2.1] at hit ⊢
        exact right i small hit
      · change paint ((reordered s).readReg64 .x3 + BitVec.ofNat 64 i) = true at hit
        change known ((reordered s).readReg64 .x3 + BitVec.ofNat 64 i)
        rw [reorderArgs.2.2.2.1] at hit ⊢
        exact modulus i small hit
    | add =>
      change r ≠ 3#5 at ne
      have choices : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 := by bv_omega
      rcases choices with rfl | rfl | rfl
      · exact left i small hit
      · exact right i small hit
      · exact modulus i small hit
    | sub =>
      change r ≠ 3#5 at ne
      have choices : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 := by bv_omega
      rcases choices with rfl | rfl | rfl
      · exact left i small hit
      · exact right i small hit
      · exact modulus i small hit
  · refine stores.trans ?_
    cases f with
    | mul =>
      change (keccakFrameSpan 0 32).map ((reordered s).readReg64 .x0 + ·) = _
      rw [reorderArgs.1]
    | add | sub => rfl

theorem fieldLeafReady (operation : FieldOp) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (left : availableSpan paint known (s.readReg64 .x0) 32)
    (right : availableSpan paint known (s.readReg64 .x1) 32)
    (modulus : availableSpan paint known (s.readReg64 .x2) (match operation with | .mul => 40 | _ => 32)) :
    ReplayReady paint known ((decodedEvents (fieldCode operation) s).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((decodedEvents (fieldCode operation) s).map observationAccesses)
      (s.readReg64 .x3 + BitVec.ofNat 64 i) := by
  obtain ⟨loads,stores⟩ := body_ready operation s paint known left right modulus
  rw [decomposition,Crypto.HMACSHA256.ARM64.decodedEvents_append,
    Crypto.HMACSHA256.ARM64.decodedEvents_append]
  constructor
  · apply keccakReadyWithReads
    intro e included a read marked
    rcases List.mem_append.mp included with earlier | final
    · rcases List.mem_append.mp earlier with first | main
      · have clean := List.all_eq_true.mp (shuffle_access operation s) _ (List.mem_map_of_mem first)
        have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp clean).1
        rw [empty] at read
        contradiction
      · exact loads _ main a read marked
    · rcases List.mem_cons.mp final with rfl | rest
      · contradiction
      · rcases List.mem_cons.mp rest with rfl | rest
        · contradiction
        · contradiction
  · intro i valid
    apply replayWritten_iff.mpr
    have seen : s.readReg64 .x3 + BitVec.ofNat 64 i ∈
        (decodedEvents (body operation) (runDecoded (shuffle operation) s)).flatMap
          (fun e => (observationAccesses e).writes) := by
      rw [stores]
      exact List.mem_map.mpr ⟨0#64 + BitVec.ofNat 64 i, List.mem_map_of_mem (List.mem_range.mpr valid),
        by rw [BitVec.zero_add]⟩
    obtain ⟨event, member, stored⟩ := List.mem_flatMap.mp seen
    exact .inr ⟨observationAccesses event,
      List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ member)),stored⟩

end Discv5.ENRDecode.ARM64
