import ImportedProofs.Discv5HandleMessage.X86_64Inspect

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def blankTrace (base work : Address) :=
  setLengthTrace base (work+72#64) ++ clearIdTrace base (work+64#64)

def blankState (base work : Address) (s : Cpu) :=
  let t := setLengthState base (work+72#64) s
  clearIdState base (work+64#64) t

theorem blank_run {work : Address} (entry : SaveEntry initial) (cur : Cursor initial 44 s)
    (arg : s.regs.r15 = work)
    (freeLength : CodeFree initial (work+72#64)) (freeId : CodeFree initial (work+64#64)) :
    Replay initial.rip (continuation initial) s (blankTrace initial.rip work)
      (blankState initial.rip work s) ∧ Cursor initial 46 (blankState initial.rip work s) := by
  obtain ⟨a,t⟩ := setLength_run entry cur (congrArg (· + 72#64) arg) freeLength
  obtain ⟨b,u⟩ := clearId_run entry t (congrArg (· + 64#64) arg) freeId
  exact ⟨a.append b,u⟩

theorem blank_memory (base work : Address) (s : Cpu) :
    (blankState base work s).mem =
      (s.mem.writeSize .q (work+72#64) s.regs.rbp).writeSize .q (work+64#64) 0 := rfl

end Discv5.HandleMessage.X86_64
