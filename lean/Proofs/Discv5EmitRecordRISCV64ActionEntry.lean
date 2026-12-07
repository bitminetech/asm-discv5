import Proofs.Discv5EmitRecordRISCV64Jump
import Proofs.Discv5ActionRISCV64Contract

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer savedGpr)

def actionStart (p : Placement) (initial : Machine) (base : Address) : Machine :=
  entered (actionArguments p initial base) (actionPC base) (actionResume base)

def enterActionTrace (p : Placement) (initial : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  prepareTrace p initial base ++ [event base 20]

structure ActionReady (p : Placement) (initial : Machine) (base : Address) (s : Machine) : Prop where
  frame : Frame p initial s
  pc : s.regs.get? .PC = some (actionPC base)
  link : s.regs.get? .x1 = some (actionResume base)
  sp : s.regs.get? .x2 = some (stack initial).base
  scratch : s.regs.get? .x10 = some (Discv5.Action.RISCV64.argScratch initial)
  kind : s.regs.get? .x11 = some kind
  size : s.regs.get? .x12 = some (BitVec.ofNat 64 (allocationSize p initial))
  savedState : s.regs.get? .x9 = some (stateAddress p initial)
  savedLength : s.regs.get? .x18 = some (lengthWord p initial)

private theorem action_keeps_stack {p : Placement} {initial : Machine} {base : Address}
    (cursor : Cursor p initial base 20 (actionArguments p initial base)) :
    (actionStart p initial base).regs.get? .x2 = some (stack initial).base := by
  unfold actionStart entered
  simp only [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .x1 .x2 _ (by decide),
    read_put_other _ .nextPC .x2 _ (by decide)]
  exact cursor.stack

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 950000 in
theorem prepare_action {p : Placement} {initial : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) :
    BodyReplay base (link initial) initial (enterActionTrace p initial base) (actionStart p initial base) ∧
      ActionReady p initial base (actionStart p initial base) := by
  obtain ⟨preparation, cursor⟩ := prepare entry
  obtain ⟨called, frame, pc, link⟩ := action_jump entry cursor
  refine ⟨preparation.append called, ⟨frame, pc, link, action_keeps_stack cursor, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, roomWithPadding, readLength,
      readContext, savedScratch, writeAdvance, prepared, Gpr.write, read_put_other, afterSave,
      push_argument _ _ _ _ _ (.inl rfl), entry.scratchReg]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize,
      writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize,
      writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, roomWithPadding, readLength,
      readContext, writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, roomWithPadding, readLength,
      writeAdvance, prepared, Gpr.write, read_put_other, read_put]

theorem allocation_bounds {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    24 + cachedLength p s ≤ allocationSize p s ∧ allocationSize p s ≤ 328 ∧ allocationSize p s % 8 = 0 := by
  have bound := entry.lengthLimit
  change cachedLength p s ≤ 300 at bound
  unfold allocationSize length dataOffset
  omega

theorem allocation_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (BitVec.ofNat 64 (allocationSize p s)).toNat = allocationSize p s := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (allocation_bounds entry).2.1 (by decide))

theorem action_stack {p : Placement} {initial s : Machine} {base : Address}
    (ready : ActionReady p initial base s) : Discv5.Bucket.RISCV64.stack s = nestedStack initial := by
  have pointer : stackPointer s = (stack initial).base := by unfold stackPointer; rw [ready.sp]; rfl
  change Region.mk (stackPointer s - 112#64) 112 = nestedStack initial
  rw [pointer]
  rfl

theorem action_link {p : Placement} {initial s : Machine} {base : Address}
    (ready : ActionReady p initial base s) : link s = actionResume base := by
  unfold link
  rw [ready.link]
  rfl

end Discv5.EmitRecord.RISCV64
