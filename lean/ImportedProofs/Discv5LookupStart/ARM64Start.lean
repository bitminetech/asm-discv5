import ImportedProofs.Discv5LookupStart.Space
import ImportedProofs.Discv5LookupStart.ARM64Insert
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def source (initial : State) : Address := initial.readReg64 (.gpr 1)

def first (initial : State) :=
  setupCall initial.pc (pushed initial 6)

def startTrace (initial : State) (l : Layout) :=
  (setupTrace initial ++ setupEvents initial.pc) ++ tableTrace initial.pc l.scratch.base

structure Start (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = top l
  work : initial.readReg64 (.gpr 0) = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  input : Source l (source initial) code
  before : Before l i book d code (source initial) initial.mem
  cap : d.capacity = i.capacity
  used : d.used = i.used
  read : (first initial).mem.canRead (l.scratch.base+8#64) 8 = true

namespace Start
variable (o : Start l i book d code initial)
include o

theorem parent : own l = ⟨(stack initial).base,96⟩ := by
  unfold own
  rw [← o.sp,o.arch]

theorem covers {q} (hit : (stack initial).Contains q) : (own l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : SaveFrame l code initial.mem (pushed initial 6).mem := by
  intro q _ free
  apply Crypto.ARM64.Imported.read8_of_cell
  exact stack_prefix_outside (bytes := savedBytes initial 6) o.entry (by rw [saved_length])
    (fun h => free (o.covers h))

theorem initial_path :
    Replay initial.pc (continuation initial) initial
      (setupTrace initial ++ setupEvents initial.pc) (first initial) := by
  have cur : Cursor initial 7 (pushed initial 6) :=
    ⟨(setup_cursor initial).1,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6)
      o.entry (by rw [saved_length])⟩
  exact (setup o.entry).append (setup_call o.entry cur)

end Start
end Discv5.LookupStart.ARM64
