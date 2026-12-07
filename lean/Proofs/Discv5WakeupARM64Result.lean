import Proofs.Discv5WakeupARM64Completed

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)
open Discv5.Zero.ARM64 (Within)

def expected (s : State) : Option Record :=
  reference (Discv5.Action.ARM64.capacity s)
    (Discv5.Action.ARM64.used s) (pingTime s) (refreshTime s) (requests s)

def Result (s t : State) : Prop :=
  let a := actionBoundary s
  match expected s with
  | none => ∀ addr, ¬ (stack s).Contains addr → ¬ (nestedStack s).Contains addr →
      t.mem.cells addr = s.mem.cells addr
  | some record =>
    t.mem.read64 (Discv5.Action.ARM64.countField a) = BitVec.ofNat 64 record.reservation.usedAfter ∧
    (∀ i < Action.actionHeader, t.mem.read8 (Discv5.Action.ARM64.output a + BitVec.ofNat 64 i) = record.reservation.byte i) ∧
    t.mem.read64 (Discv5.Action.ARM64.output a + 16#64) = record.wakeTime ∧
    ∀ addr, ¬ (stack s).Contains addr → ¬ (nestedStack s).Contains addr →
      ¬ Discv5.Action.ARM64.WrittenByAppend a addr → t.mem.cells addr = s.mem.cells addr

theorem ActionView.written {s a : State} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.ARM64.WrittenByAppend a = Discv5.Action.ARM64.WrittenByAppend (actionBoundary s) := by
  obtain ⟨_, _, out, count⟩ := view.values
  have size : Discv5.Action.ARM64.size a = Discv5.Action.ARM64.size (actionBoundary s) := congrArg BitVec.toNat view.size
  funext addr
  unfold Discv5.Action.ARM64.WrittenByAppend
  rw [out, count, size]

private theorem offset_eq {base : Address} {i j : Nat} (lessI : i < 2^64) (lessJ : j < 2^64)
    (eq : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have cancel := congrArg (fun a : Address => a - base) eq
  dsimp only at cancel
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at cancel
  have nat := congrArg BitVec.toNat cancel
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lessI, Nat.mod_eq_of_lt lessJ] at nat

private theorem store_header_apart (output : Address) (i : Nat) (fits : i < Action.actionHeader) :
    ¬ Within (output + 16#64) 8 (output + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, address⟩
  change i < 16 at fits
  rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at address
  have same := offset_eq (by omega : i < 2^64) (by omega : 16 + j < 2^64) address
  omega

theorem complete_result {actual : Nat} {s t a b : State} (entry : Entry actual s)
    (view : ActionView a (actionBoundary s))
    (actionKind : a.readReg64 .x1 = kind)
    (result : Discv5.Action.ARM64.Result a b)
    (mem : t.mem = (afterPayload s.pc b).mem)
    (deadline : b.readReg64 (.gpr 20) = expectedDeadline s) :
    Result s t := by
  open Discv5.Action.ARM64 in
  let valid := view.entry entry.action
  let out := output a
  obtain ⟨cap, usedCount, outputSame, countSame⟩ := view.values
  have sizeEq : size a = 24 := congrArg BitVec.toNat view.size
  have kindEq : Discv5.Action.ARM64.kind a = kind := actionKind
  have firstMemory : a.mem = spilled s := view.mem.trans (pushed_memory s)
  have beforeOutside {addr : Address} (outside : ¬ (stack s).Contains addr) : a.mem.cells addr = s.mem.cells addr :=
    view.mem ▸ spilled_cells entry.frame outside
  obtain ⟨_, initialCap, initialUsed⟩ := allocation_metadata entry
  have referenceEq :
      Action.reference (capacity s) (used s) length kind =
        Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) := by
    rw [cap, usedCount, initialCap, initialUsed, sizeEq, kindEq]
    rfl
  unfold Result expected reference
  dsimp only
  rw [referenceEq]
  by_cases fit : size a ≤ available a
  · let reservation : Action.Reservation :=
      ⟨Action.bufferHeader + used a, size a, used a + size a, Discv5.Action.ARM64.kind a⟩
    have decision : Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) = some reservation :=
      Action.reference_fits fit
    rw [decision]
    dsimp only [Option.map]
    unfold Discv5.Action.ARM64.Result at result
    rw [decision] at result
    have window := capacity_success valid fit
    have loan := borrow_valid valid
    change (buffer a).toNat + capacity a ≤ 2^64 at loan
    have offsetBounds : Action.bufferHeader + used a + 24 ≤ capacity a := sizeEq ▸ window
    have outNat : (output a).toNat = (buffer a).toNat + (Action.bufferHeader + used a) := by
      unfold output
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Action.bufferHeader + used a < 2^64),
        Nat.mod_eq_of_lt (by omega : (buffer a).toNat + (Action.bufferHeader + used a) < 2^64)]
    have notZero : b.readReg64 .x0 ≠ 0#64 := by
      rw [result.1]
      intro zero
      rw [zero] at outNat
      change 0 = (buffer a).toNat + (Action.bufferHeader + used a) at outNat
      unfold Action.bufferHeader at outNat
      omega
    have writeAt : payloadAddress b = output a + 16#64 := congrArg (· + 16#64) result.1
    have finalMemory : t.mem = b.mem.write64 (output a + 16#64) (expectedDeadline s) := by
      rw [mem, afterPayload, if_neg notZero, writeAt, deadline]
      rfl
    have countApart (i : Nat) (fits : i < 8) :
        ¬ Within (output a + 16#64) 8 (countField a + BitVec.ofNat 64 i) := by
      rintro ⟨j, hj, address⟩
      unfold countField output at address
      simp only [BitVec.add_assoc] at address
      change buffer a + (BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
        buffer a + (BitVec.ofNat 64 (Action.bufferHeader + used a) +
          (BitVec.ofNat 64 16 + BitVec.ofNat 64 j)) at address
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at address
      have nonwrap := offset_eq (by omega : 16 + i < 2^64)
        (by omega : Action.bufferHeader + used a + (16+j) < 2^64) address
      unfold Action.bufferHeader at nonwrap
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← countSame, finalMemory, read64_write64_disjoint _ _ _ _ countApart]
      exact result.2.1
    · intro i inside
      rw [← outputSame, finalMemory]
      unfold Memory.read8
      rw [write64_outside _ _ _ _ (store_header_apart _ _ inside)]
      exact result.2.2.1 i (by change i < size a; rw [sizeEq]; change i < 16 at inside; omega)
    · rw [← outputSame, finalMemory, read64_write64]
      rfl
    · intro addr outside nested written
      have notWritten : ¬ WrittenByAppend a addr := by simpa only [view.written] using written
      have apart : ¬ Within (output a + 16#64) 8 addr := by
        rintro ⟨i, hi, rfl⟩
        apply notWritten
        apply Or.inr
        rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
        exact Discv5.Bucket.ARM64.offset_in (output_valid valid fit) (by change 16 + i < size a; omega)
      rw [finalMemory, write64_outside _ _ _ _ apart]
      exact (result.2.2.2 _ (by simpa only [view.frame] using nested) notWritten).trans (beforeOutside outside)
  · have decision : Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) = none :=
      Action.reference_short (Nat.lt_of_not_ge fit)
    rw [decision]
    unfold Discv5.Action.ARM64.Result at result
    rw [decision] at result
    intro addr outside nested
    rw [mem, afterPayload, if_pos (show b.readReg64 .x0 = 0#64 from result.1)]
    exact (result.2 _ (by simpa only [view.frame] using nested)).trans (beforeOutside outside)

end Discv5.Wakeup.ARM64
