import ImportedProofs.Secp256k1Verify.ARM64.Dispatch
import ImportedProofs.Secp256k1Verify.ARM64.Exit

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion
  stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister writeWords_canRead
  writeWords_word read64_eq_of_cells)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.ARM64 (wrapperScope)

attribute [local irreducible] runDecoded

def spilled (s : State) := stackRegion s.sp 96

theorem spilled_slice (s : State) : spilled s = regionSlice (stack s) 1760 96 :=
  (stackRegion_slice s.sp 1856 1760 96 (by decide)).symm

theorem Entry.spillInside {s : State} (h : Entry s) (p : Word) (inside : (spilled s).Contains p) :
    (stack s).Contains p :=
  regionSlice_inside _ 1760 96 h.stackGrant.toReadable.valid (by change 1760 + 96 ≤ 1856; decide)
    p (spilled_slice s ▸ inside)

theorem Entry.liftAvoidsSaved {s : State} (h : Entry s) (p : Word) (inside : (spilled s).Contains p) :
    ¬ (wrapperScope (liftState s)).exclusive p := by
  intro hit
  have hs := spilled_slice s ▸ inside
  rcases h.liftScope p hit with frame | slot
  · exact regionSlices_disjoint _ 480 448 1760 96 h.stackGrant.toReadable.valid
      (by decide) (by change 1760 + 96 ≤ 1856; decide) p ⟨frame, hs⟩
  · exact regionSlices_disjoint _ 928 96 1760 96 h.stackGrant.toReadable.valid
      (by decide) (by change 1760 + 96 ≤ 1856; decide) p ⟨slot, hs⟩

theorem Entry.liftAvoidsOutsideStack {s : State} (h : Entry s) (p : Word)
    (outside : ¬ (stack s).Contains p) : ¬ (wrapperScope (liftState s)).exclusive p := by
  intro hit
  apply outside
  rcases h.liftScope p hit with frame | slot
  · exact regionSlice_inside _ 480 448 h.stackGrant.toReadable.valid
      (by change 480 + 448 ≤ 1856; decide) p frame
  · exact regionSlice_inside _ 928 96 h.stackGrant.toReadable.valid
      (by change 928 + 96 ≤ 1856; decide) p slot

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem Entry.restoreSpills {s t : State} (h : Entry s)
    (sameSP : t.sp = s.sp - 928#64)
    (sameCells : ∀ p, (spilled s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p) :
    ExitAccess t ∧ ∀ i : Fin 12, t.mem.read64
      (t.sp + 832#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  have region : (spilled s).Valid := stackRegion_valid _ _ (by have := h.stackSize; omega)
  have ptr : t.sp + 832#64 = (spilled s).base := by
    rw [sameSP]
    change s.sp - 928#64 + 832#64 = s.sp - 96#64
    bv_omega
  have readFrame i (fits : i + 8 ≤ 96) :
      (frameMem s 96#64).canRead ((spilled s).base + BitVec.ofNat 64 i) 8 = true :=
    writeWords_canRead _ _ _ _ _ _
      (caller_region_read _ _ region (fun p hp => h.stackGrant.toReadable.bytes p (h.spillInside p hp))
        i 8 fits)
  have kept (i j : Nat) (hi : i + 8 ≤ 96) (hj : j < 8) :
      t.mem.cells ((spilled s).base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
        (frameMem s 96#64).cells ((spilled s).base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    apply sameCells
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ region _ (by change i + j < 96; omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ptr]
    exact h.saveAccess.frameAligned
  · intro i
    rw [ptr, canRead_cells_eq _ _ _ _ (fun j hj => kept (8 * i.val) j (by have := i.isLt; omega) hj)]
    exact readFrame _ (by have := i.isLt; omega)
  · intro i
    rw [ptr]
    trans (frameMem s 96#64).read64 ((spilled s).base + BitVec.ofNat 64 (8 * i.val))
    · apply read64_eq_of_cells
      intro j
      exact kept (8 * i.val) j.val (by have := i.isLt; omega) j.isLt
    · exact writeWords_word _ _ _ _ _ i.isLt (by decide)

def hasRejectedTrace (s out : State) (trace : List InstructionObservation) : Prop :=
  ∃ before frontTrace, hasDispatchTrace s before frontTrace ∧ trace = frontTrace ++ decodedEvents leave before ∧
    before.pc = s.pc + 0x300#64 ∧ before.sp = s.sp - 928#64 ∧ before.readReg64 .x0 = 5#64 ∧
    ExitAccess before ∧ out = runDecoded leave before

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem Entry.reject {s : State} (h : Entry s) (badKey : liftX (inputTag s) (inputX s) = none) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ hasRejectedTrace s out events ∧
      events.length ≤ 120025 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 5#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, t, replay, cost, sp, live, _, memory, traced, result⟩ := h.replay_dispatch
  simp only [badKey] at result
  obtain ⟨guard, saved⟩ := h.restoreSpills sp (fun p hp => memory p (h.liftAvoidsSaved p hp))
  have exit := exit_effect t guard
  have tail := exit_step result.1 (replay.keeps_code (h.code .verify)) live guard
  have bound : (events ++ decodedEvents leave t).length ≤ 120025 := by
    rw [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    change events.length + 8 ≤ 120025
    omega
  refine ⟨_, _, replay.append tail, ⟨t, events, traced, rfl, result.1, sp, result.2, guard, rfl⟩, bound, exit.pc.trans ?_, exit.live.trans live,
    exit.stack.trans ?_, exit.status.trans result.2, fun i => (exit.saved i).trans (saved i), ?_⟩
  · simpa only [BitVec.add_assoc] using saved 1
  · rw [sp, BitVec.sub_add_cancel]
  · intro p hp
    rw [exit.memory]
    exact (memory p (h.liftAvoidsOutsideStack p hp)).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) h.liftRegisters.memory).symm.trans
        (h.liftMemoryOutsideStack p hp))

end Discv5.Imported.Secp256k1Verify.ARM64
