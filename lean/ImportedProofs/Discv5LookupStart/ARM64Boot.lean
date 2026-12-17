import ImportedProofs.Discv5LookupStart.ARM64Start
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

def boot (initial : State) (l : Layout) :=
  table initial.pc l.state (first initial)

namespace Start
variable (o : Start l i book d code initial)
include o

theorem space : Space l d (reserve l code) := o.before.state.space

theorem boot_save : SaveFrame l code initial.mem (boot initial l).mem := o.save

theorem path : Replay initial.pc (continuation initial) initial (startTrace initial l) (boot initial l) := by
  have flag := (o.save.same o.space).next o.before.state
  have root := flag.data.state
  have cur : Cursor initial 9 (first initial) :=
    ⟨rfl,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6) o.entry (by rw [saved_length])⟩
  have work : (first initial).readReg64 (.gpr 28) = l.scratch.base := o.work
  exact o.initial_path.append (table_run o.entry cur work o.read root).1

theorem origin : Before l i book d code (source initial) (boot initial l).mem :=
  o.before.save o.envelope o.input o.boot_save

end Start
end Discv5.LookupStart.ARM64
