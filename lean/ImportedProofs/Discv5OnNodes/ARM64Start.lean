import ImportedProofs.Discv5OnNodes.Keep
import Proofs.Discv5OnNodesARM64Choices
import Equal.Discv5MsgFieldARM64
import Equal.Discv5ItemUIntARM64
import Equal.Discv5LoadBEARM64
import Equal.Discv5RequestMatchARM64
import Equal.Discv5RequestEndARM64
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

def startTrace (initial : State) :=
  setupTrace initial

structure Start (l : Layout) (i : Input) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = top l
  work : initial.readReg64 (.gpr 0) = l.scratch.base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  retire : Space l d (reserve l code)
  before : Supplied l i d initial.mem

namespace Start
variable (o : Start l i d code initial)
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
    Replay initial.pc (continuation initial) initial (startTrace initial) (pushed initial 6) :=
  setup o.entry

end Start
end Discv5.OnNodes.ARM64
