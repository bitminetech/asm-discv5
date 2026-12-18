import ImportedProofs.Discv5HandleMessage.ARM64Inspect

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def blankTrace (base work : Address) :=
  setLengthTrace base (work+72#64) ++ clearIdTrace base (work+64#64)

def blankState (base work n : Address) (s : State) :=
  let t := setLengthState base (work+72#64) n s
  clearIdState base (work+64#64) 0 t

theorem blank_run {work n : Address} (entry : SaveEntry initial) (cur : Cursor initial 53 s)
    (arg : s.readReg64 (.gpr 28) = work)
    (len : s.readReg64 (.gpr 20) = n)
    (length : s.mem.canWrite (work+72#64) 8 = true)
    (blank : (s.mem.write64 (work+72#64) n).canWrite (work+64#64) 8 = true)
    (freeLength : CodeFree initial (work+72#64)) (freeId : CodeFree initial (work+64#64)) :
    Replay initial.pc (continuation initial) s (blankTrace initial.pc work)
      (blankState initial.pc work n s) ∧ Cursor initial 55 (blankState initial.pc work n s) := by
  obtain ⟨a,t⟩ := setLength_run entry cur (congrArg (· + 72#64) arg) len length freeLength
  obtain ⟨b,u⟩ := clearId_run entry t (congrArg (· + 64#64) arg) (word := 0) rfl blank freeId
  exact ⟨a.append b,u⟩

theorem blank_memory (base work n : Address) (s : State) :
    (blankState base work n s).mem =
      (s.mem.write64 (work+72#64) n).write64 (work+64#64) 0 := rfl

end Discv5.HandleMessage.ARM64
