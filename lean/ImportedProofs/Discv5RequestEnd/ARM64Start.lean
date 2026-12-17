import ImportedProofs.Discv5RequestEnd.Routing
import Proofs.Discv5RequestEndARM64Capture
import Equal.Discv5LookupAdvanceARM64
import Equal.Discv5NodeFindARM64
import Equal.Discv5CandidateFindARM64
import Equal.Discv5NodeRemoveARM64
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def source (initial : State) : Address := initial.readReg64 (.gpr 1)

def statusArg (initial : State) : Address := initial.readReg64 (.gpr 2)

def first (initial : State) :=
  setupCall initial.pc (pushed initial 6)

structure Start (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = top l
  work : initial.readReg64 (.gpr 0) = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  req : source initial = i.request
  ok : statusArg initial = i.success
  before : ∃ r, Before l i book d code r initial.mem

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

theorem space : Space l d (reserve l code) := o.before.elim fun _ h => h.space

end Start
end Discv5.RequestEnd.ARM64
