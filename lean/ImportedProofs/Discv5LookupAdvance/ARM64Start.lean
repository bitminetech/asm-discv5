import ImportedProofs.Discv5LookupAdvance.Result
import Proofs.Discv5LookupAdvanceARM64Tag
import Equal.Discv5RequestStartARM64
import Equal.Discv5LookupDistancesARM64
import Equal.Discv5EmitDoneARM64
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def first (initial : State) :=
  setupCall initial.pc (pushed initial 6)

def startTrace (initial : State) (l : Layout) (i : Input) :=
  (setupTrace initial ++ setupEvents initial.pc) ++ activeTrace initial.pc (lookupArea l i.lookup).base

structure Start (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = level l
  work : initial.readReg64 (.gpr 0) = l.scratch.base
  peer : initial.readReg64 (.gpr 1) = (lookupArea l i.lookup).base
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Envelope l code
  validInput : i.Valid
  state : StateAt l d (loan l code) i.free initial.mem
  flag : initial.mem.read64 ((lookupArea l i.lookup).base+32) = i.active
  live : i.active ≠ 0 → Remaining l i peers 0 initial.mem
  cap : d.capacity = i.capacity
  used : d.used = i.used
  read : (first initial).mem.canRead ((lookupArea l i.lookup).base+32#64) 8 = true

namespace Start
variable (o : Start l i peers d code initial)
include o

theorem parent : outer l = ⟨(stack initial).base,96⟩ := by
  unfold outer Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (outer l).Contains q := by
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
end Discv5.LookupAdvance.ARM64
