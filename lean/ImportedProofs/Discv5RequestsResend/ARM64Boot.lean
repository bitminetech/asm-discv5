import ImportedProofs.Discv5RequestsResend.ARM64Start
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

namespace Start
variable (o : Start l i a code initial)
include o

theorem path : Replay initial.pc (continuation initial) initial (startTrace initial l) (boot initial l) := by
  have stable := save_core o.space o.data o.save
  have cur : Cursor initial 9 (first initial) :=
    ⟨rfl,o.entry.running,caller_image_after_pushes (bytes := savedBytes initial 6) o.entry (by rw [saved_length])⟩
  have work : (first initial).readReg64 (.gpr 28) = l.scratch.base := o.work
  exact o.initial_path.append (table_run o.entry cur work o.read stable.state).1

theorem boot_save : Reply.SaveFrame l code initial.mem (boot initial l).mem := o.save

theorem origin : Round l code a initial.mem (boot initial l).mem i 0 :=
  begin_round o.space o.data o.node o.boot_save

end Start
end Discv5.RequestsResend.ARM64
