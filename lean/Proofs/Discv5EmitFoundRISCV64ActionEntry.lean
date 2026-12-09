import Proofs.Discv5EmitFoundRISCV64Jump
import Proofs.Discv5ActionRISCV64Contract

namespace Discv5.EmitFound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer savedGpr)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def actionStart (p : Placement) (initial : Machine) (base : Address) : Machine :=
  entered (actionArguments p initial base) (actionPC base) (actionResume base)

def enterActionTrace (initial : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  prepareTrace initial base ++ [event base 22]

structure ActionReady (p : Placement) (initial : Machine) (base : Address) (s : Machine) : Prop where
  frame : Frame p initial s
  pc : s.regs.get? .PC = some (actionPC base)
  link : s.regs.get? .x1 = some (actionResume base)
  sp : s.regs.get? .x2 = some (stack initial).base
  scratch : s.regs.get? .x10 = some (Discv5.Action.RISCV64.argScratch initial)
  kind : s.regs.get? .x11 = some 2
  size : s.regs.get? .x12 = some (BitVec.ofNat 64 (length (cachedLength p initial)))
  savedTarget : s.regs.get? .x9 = some (byteList initial)
  savedFound : s.regs.get? .x18 = some (cacheLengthWord p initial)
  savedScratch : s.regs.get? .x26 = some (Discv5.Action.RISCV64.argScratch initial)

theorem prepare_action {p : Placement} {initial : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) :
    BodyReplay base (link initial) initial (enterActionTrace initial base) (actionStart p initial base) ∧
      ActionReady p initial base (actionStart p initial base) := by
  obtain ⟨preparation, cursor⟩ := prepare entry
  obtain ⟨called, frame, pc, ra⟩ := action_jump entry cursor
  refine ⟨preparation.append called, ⟨frame, pc, ra, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold actionStart entered
    simp (config := {decide := true}) only [read_put_other, cursor.stack]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, lengthUnaligned,
      savedLength, cachePointer, cacheOffset, cacheHigh, savedScratch, writeAdvance, prepared, Gpr.write,
      read_put_other, afterSave, push_argument _ _ _ _ _ (.inl rfl), entry.scratchReg]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments,
      writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize,
      writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, lengthUnaligned,
      savedLength, cachePointer, writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, lengthUnaligned,
      savedLength, writeAdvance, prepared, Gpr.write, read_put_other, read_put]
  · simp (config := {decide := true}) only [actionStart, entered, actionArguments, actionSize, lengthUnaligned,
      savedLength, cachePointer, cacheOffset, cacheHigh, savedScratch, writeAdvance, prepared, Gpr.write,
      read_put_other, read_put]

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

end Discv5.EmitFound.RISCV64
