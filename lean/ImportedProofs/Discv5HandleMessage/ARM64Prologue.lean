import ImportedProofs.Discv5HandleMessage.Borrow
import ImportedProofs.Discv5HandleMessage.ARM64Exit

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 445000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (stack pushed savedBytes saved_length setupTrace)
variable {d : SendMessage.Input}

def prologue (initial : State) :=
  setupTrace initial

theorem prologue_run (entry : SaveEntry initial)
    (arg : initial.readReg64 (.gpr 0) = l.scratch.base) (v : l.Valid d)
    (input : Incoming l initial.mem plaintext offset)
    (sep : ∀ q, Borrowed l q → ¬(stack initial).Contains q) :
    let t := pushed initial 6
    Replay initial.pc (continuation initial) initial (prologue initial) t ∧
    Cursor initial 7 t ∧ t.sp = (stack initial).base ∧ t.readReg64 (.gpr 0) = l.scratch.base ∧
    fixedRegs t = fixedRegs initial ∧
    Incoming l t.mem plaintext offset ∧ Retained l initial.mem t.mem := by
  let t := pushed initial 6
  have saved : Shield (Borrowed l) initial.mem t.mem := by
    constructor
    intro q hit
    apply Crypto.ARM64.Imported.read8_of_cell
    exact stack_prefix_outside (bytes := savedBytes initial 6) entry (by rw [saved_length])
      (sep q hit)
  obtain ⟨plain,held⟩ := after_save v input saved
  obtain ⟨pc,sp,_,live,work,_⟩ := setup_cursor initial
  have cur : Cursor initial 7 t :=
    ⟨pc,live.trans entry.running,caller_image_after_pushes (bytes := savedBytes initial 6) entry (by rw [saved_length])⟩
  exact ⟨setup entry,cur,sp,work.trans arg,rfl,plain,held⟩

end Discv5.HandleMessage.ARM64
