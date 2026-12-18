import ImportedProofs.Discv5HandleMessage.ARM64Short
import ImportedProofs.Discv5HandleMessage.ARM64Return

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


def LocalReturn (initial : State) (xs : List Access) (t : State) :=
  Replay initial.pc (continuation initial) initial xs t ∧ t.pc = continuation initial

theorem short_complete (entry : SaveEntry initial)
    (arg : initial.readReg64 (.gpr 0) = l.scratch.base) (v : l.Valid d)
    (input : Incoming l initial.mem plaintext offset)
    (sep : ∀ q, Borrowed l q → ¬(stack initial).Contains q)
    (small : plaintext.size < 2)
    (read : (pushed initial 6).mem.canRead (l.plaintext.base + 16#64) 8 = true)
    (restore : ∀ q, (stack initial).Contains q → (pushed initial 6).mem.canRead q 1 = true) :
    reference plaintext.data.toList = .short ∧
    (∃ xs t, LocalReturn initial xs t) ∧
    ∀ xs t, LocalReturn initial xs t →
      xs = shortTrace initial l ∧ xs.length = 20 ∧
      t.mem = (pushed initial 6).mem ∧ Retained l initial.mem t.mem ∧
      OnPing.ARM64.Returned initial t := by
  obtain ⟨decision,t,run,frame,kept,abi⟩ :=
    short_run entry arg v input sep small read restore
  refine ⟨decision,⟨_,t,run,abi.pc⟩,?_⟩
  rintro xs u ⟨path,pc⟩
  obtain ⟨rfl,rfl⟩ := run.return_unique path abi.pc pc
  exact ⟨rfl,short_length initial l,frame,kept,abi⟩

end Discv5.HandleMessage.ARM64
