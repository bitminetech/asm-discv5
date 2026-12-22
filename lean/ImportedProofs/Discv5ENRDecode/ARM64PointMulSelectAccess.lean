import ImportedProofs.Discv5ENRDecode.ARM64PointMulChildren

namespace Discv5.ENRDecode.ARM64.PointMul

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointMul Crypto.Secp256k1.PointMul.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

private theorem selectionReads (pc sp : BitVec 64) (i : Fin 12)
    (event : InstructionObservation) (included : event ∈ selectTrace pc sp i)
    (a : BitVec 64) (read : a ∈ (observationAccesses event).reads) :
    ∃ j < 96, a = sp + BitVec.ofNat 64 j ∨ a = sp + 96#64 + BitVec.ofNat 64 j := by
  simp only [selectTrace, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a ∈ (List.range 8).map (fun j => sp + wordOffset i.val + BitVec.ofNat 64 j) at read
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp read
    have := List.mem_range.mp small
    refine ⟨8 * i.val + j, by have := i.isLt; omega, .inl ?_⟩
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  · change a ∈ (List.range 8).map (fun j => sp + (wordOffset i.val + 96#64) + BitVec.ofNat 64 j) at read
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp read
    have := List.mem_range.mp small
    refine ⟨8 * i.val + j, by have := i.isLt; omega, .inr ?_⟩
    rw [BitVec.add_comm (wordOffset i.val), ← BitVec.add_assoc, wordOffset, BitVec.add_assoc (sp + 96#64), ← BitVec.ofNat_add]
  all_goals exact nomatch read

private theorem selectionGrants {s : State} {bit : Bool} (ready : SelectInput s bit) (i : Fin 12) :
    SelectGrant (selectPrefix s i.val) := by
  let mid := selectPrefix s i.val
  have before := selectPrefix_effect s bit ready i.val i.isLt.le
  have lhs : selectAddress mid = s.sp + wordOffset i.val := by rw [selectAddress, before.stack, before.cursor]
  have rhs : selectOther mid = s.sp + 96#64 + wordOffset i.val := by
    rw [selectOther, before.alternate, ready.alternate, before.cursor]
  constructor
  · unfold State.spAligned
    rw [before.stack]
    exact ready.aligned
  · rw [lhs, before.memory]
    exact writeWords_canRead _ _ _ _ _ _ (ready.readable i)
  · rw [rhs, before.memory, BitVec.add_assoc, BitVec.add_comm (96#64)]
    exact writeWords_canRead _ _ _ _ _ _ (ready.right i)
  · rw [lhs, before.memory, writeWords_canWrite]
    exact ready.write i

theorem pointMulSelectReady {s : State} {bit : Bool} (ready : SelectInput s bit) (n : Nat) (fits : n ≤ 12)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (zero : availableSpan paint known s.sp 96) (one : availableSpan paint known (s.sp + 96#64) 96) :
    ReplayReady paint known ((selectEvents s n).map observationAccesses) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    let i : Fin 12 := ⟨n, by omega⟩
    let atWord := selectPrefix s n
    have pre := selectPrefix_effect s bit ready n i.isLt.le
    have addrLeft : atWord.sp = s.sp := pre.stack
    have addrRight : atWord.readReg64 .x11 = s.sp + 96#64 := pre.alternate.trans ready.alternate
    rw [selectEvents, List.map_append, replayReady_append]
    refine ⟨ih (by omega), ?_⟩
    rw [selectWord_observes _ i (selectionGrants ready i) pre.cursor (by rw [addrRight, addrLeft]), addrLeft]
    apply keccakReadyWithReads
    intro event m a read marked
    obtain ⟨j, small, addr | addr⟩ := selectionReads _ _ i event m a read
    · rw [addr] at marked ⊢
      exact availableSpan_after zero _ j small marked
    · rw [addr] at marked ⊢
      exact availableSpan_after one _ j small marked

end Discv5.ENRDecode.ARM64.PointMul
