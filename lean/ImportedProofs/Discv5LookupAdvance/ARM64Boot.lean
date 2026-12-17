import ImportedProofs.Discv5LookupAdvance.ARM64Start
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

def boot (initial : State) (i : Input) :=
  activeState initial.pc i.active (first initial)

namespace Start
variable (o : Start l i peers d code initial)
include o

theorem space : Space l d (loan l code) := o.state.space

theorem boot_save : SaveFrame l code initial.mem (boot initial i).mem := o.save

theorem path : Replay initial.pc (continuation initial) initial (startTrace initial l i) (boot initial i) := by
  have stable := ((o.save.same o.space).state o.space.valid).inside (lookup_inside o.space.valid i.lookup)
  have flag := (stable.word 32 (by change 32+8 ≤ 1848; decide)).trans o.flag
  have cur : Cursor initial 9 (first initial) :=
    ⟨rfl,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6) o.entry (by rw [saved_length])⟩
  have work : (first initial).readReg64 (.gpr 19) = (lookupArea l i.lookup).base := o.peer
  exact o.initial_path.append (active_run o.entry cur work o.read flag).1

theorem origin (onFlag : i.active ≠ 0) :
    Round l i peers initial.mem d code (beginSearch i) 0 (boot initial i).mem :=
  Round.start o.state (o.live onFlag) o.boot_save

theorem idle (off : i.active = 0) :
    Outcome l i peers d code initial.mem (boot initial i).mem (reference i) := by
  rw [reference,if_pos off]
  exact .idle (o.boot_save.same o.space)

end Start
end Discv5.LookupAdvance.ARM64
