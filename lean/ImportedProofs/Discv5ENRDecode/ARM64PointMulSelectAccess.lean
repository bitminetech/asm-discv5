import ImportedProofs.Discv5ENRDecode.ARM64PointFieldAccess
import ImportedProofs.Secp256k1PointMul.ARM64.Mask
import ImportedProofs.Secp256k1PointMul.ARM64.SelectPublic

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.Imported.Secp256k1PointMul.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem selectionReads (pc sp : BitVec 64) (i : Fin 12)
    (event : InstructionObservation) (included : event ∈ selectTrace pc sp (sp + 96#64) i)
    (a : BitVec 64) (read : a ∈ (observationAccesses event).reads) :
    ∃ j < 96, a = sp + BitVec.ofNat 64 j ∨ a = sp + 96#64 + BitVec.ofNat 64 j := by
  simp only [selectTrace, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a ∈ (List.range 8).map (fun j => sp + wordOffset i.val + BitVec.ofNat 64 j) at read
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp read
    have := List.mem_range.mp small
    refine ⟨8 * i.val + j, by have := i.isLt; omega, .inl ?_⟩
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  · change a ∈ (List.range 8).map (fun j => sp + 96#64 + wordOffset i.val + BitVec.ofNat 64 j) at read
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp read
    have := List.mem_range.mp small
    refine ⟨8 * i.val + j, by have := i.isLt; omega, .inr ?_⟩
    rw [wordOffset, BitVec.add_assoc (sp + 96#64), ← BitVec.ofNat_add]
  all_goals exact nomatch read

private theorem selectionGrants {s : State} {bit : Bool} (ready : SelectInput s bit) (i : Fin 12) :
    SelectGrant (selectPrefix s i.val) := by
  let mid := selectPrefix s i.val
  have before := selectPrefix_effect s bit ready i.val i.isLt.le
  have lhs : selectAddress mid = s.sp + wordOffset i.val := by rw [selectAddress, before.stack, before.cursor]
  have rhs : selectOther mid = s.sp + 96#64 + wordOffset i.val := by
    rw [selectOther, before.candidate, ready.candidate, before.cursor]
    rfl
  constructor
  · unfold State.spAligned
    rw [before.stack]
    exact ready.aligned
  · rw [lhs, before.memory]
    exact writeWords_canRead _ _ _ _ _ _ (ready.readable i)
  · rw [rhs, before.memory]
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
    have addrRight : atWord.readReg64 .x11 = s.sp + 96#64 := pre.candidate.trans ready.candidate
    rw [selectEvents, List.map_append, replayReady_append]
    refine ⟨ih (by omega), ?_⟩
    rw [selectWord_observes _ i (selectionGrants ready i) pre.cursor, addrLeft, addrRight]
    apply keccakReadyWithReads
    intro event m a read marked
    obtain ⟨j, small, addr | addr⟩ := selectionReads _ _ i event m a read
    · rw [addr] at marked ⊢
      exact availableSpan_after zero _ j small marked
    · rw [addr] at marked ⊢
      exact availableSpan_after one _ j small marked

theorem pointMulMaskReady {s : State} (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x20) 32) :
    ReplayReady paint known ((maskEvents s).map observationAccesses) := by
  apply keccakReadyWithReads
  intro e member a read mark
  simp only [maskEvents, List.mem_append, List.mem_singleton] at member
  rcases member with (pfx | rfl) | tail
  · change e ∈ instructionObservation limbIndex s ::
      [instructionObservation (.ldr .W64 .X64 false .x10 scalarOperand) (execute limbIndex s)] at pfx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pfx
    rcases pfx with rfl | rfl
    · exact nomatch read
    · change a ∈ (List.range 8).map (fun j => (evalAddrMode (execute limbIndex s) scalarOperand).1 +
        BitVec.ofNat 64 j) at read
      obtain ⟨j, finite, rfl⟩ := List.mem_map.mp read
      have small := List.mem_range.mp finite
      rw [limb_setup s i counter, scalarAddress, BitVec.add_assoc, ← BitVec.ofNat_add] at mark ⊢
      exact input (8 * (i.val / 64) + j) (by have := i.isLt; omega) mark
  · exact nomatch read
  · rw [wrapperNoRead_events (ops := scalarTail) (by decide) _ _ tail] at read
    exact nomatch read

end Discv5.ENRDecode.ARM64
