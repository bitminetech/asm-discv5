import ImportedProofs.Discv5RequestsResend.Round
import ImportedProofs.Discv5RequestsResend.ARM64Deposit
import ImportedProofs.Discv5RequestsResend.ARM64Endpoint
import ImportedProofs.Discv5RequestsResend.ARM64Stores
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

def first (initial : State) :=
  setupCall initial.pc (pushed initial 6)

def boot (initial : State) (l : Layout) :=
  table initial.pc l.state (first initial)

def startTrace (initial : State) (l : Layout) :=
  (setupTrace initial ++ setupEvents initial.pc) ++ tableTrace initial.pc l.scratch.base

structure Start (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = l.sp
  work : initial.readReg64 (.gpr 0) = l.scratch.base
  peer : initial.readReg64 (.gpr 1) = (record l a.val).base
  image : ∀ q, (callerCode initial).Contains q → code q
  space : Space l i code
  data : Core initial.mem l i
  node : Node initial.mem (record l a.val).base i
  counts : Counts l initial.mem
  read : (first initial).mem.canRead (l.scratch.base+8#64) 8 = true

namespace Start
variable (o : Start l i a code initial)
include o

theorem parent : upper l = ⟨(stack initial).base,96⟩ := by
  unfold upper Layout.linkBytes
  rw [← o.sp,o.arch]
  change (⟨(stack initial).base+0#64,_⟩ : Crypto.Baseline.Region) = _
  rw [BitVec.add_zero]

theorem covers {q} (hit : (stack initial).Contains q) : (upper l).Contains q := by
  rw [o.parent]
  exact hit

theorem save : Reply.SaveFrame l code initial.mem (pushed initial 6).mem := by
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
end Discv5.RequestsResend.ARM64
