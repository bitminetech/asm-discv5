import ImportedProofs.Discv5RequestsResend.X86_64Start
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

namespace Start
variable (o : Start l i a code initial)
include o

theorem path : Replay initial.rip (continuation initial) initial (startTrace initial l) (boot initial l) := by
  have stable := save_core o.space o.data o.save
  have cur : Cursor initial 9 (first initial) :=
    ⟨rfl,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  have work : (first initial).regs.r15 = l.scratch.base := o.work
  have word : (first initial).mem.readSize .q (l.scratch.base+8) = l.state := by
    rw [byteView_read64]
    exact stable.state
  exact o.initial_path.append (table_run o.entry cur work word).1

theorem boot_save : Reply.SaveFrame l code (byteView initial.mem) (byteView (boot initial l).mem) := o.save

theorem origin : Round l code a (byteView initial.mem) (byteView (boot initial l).mem) i 0 :=
  begin_round o.space o.data o.node o.boot_save

end Start
end Discv5.RequestsResend.X86_64
