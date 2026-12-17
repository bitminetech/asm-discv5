import ImportedProofs.Discv5LookupStart.X86_64Start
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def boot (initial : Cpu) (l : Layout) :=
  table initial.rip l.state (first initial)

namespace Start
variable (o : Start l i book d code initial)
include o

theorem space : Space l d (reserve l code) := o.before.state.space

theorem boot_save : SaveFrame l code (byteView initial.mem) (byteView (boot initial l).mem) := o.save

theorem path : Replay initial.rip (continuation initial) initial (startTrace initial l) (boot initial l) := by
  have flag := (o.save.same o.space).next o.before.state
  have root := flag.data.state
  have cur : Cursor initial 9 (first initial) :=
    ⟨rfl,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  have work : (first initial).regs.r15 = l.scratch.base := o.work
  have word : (first initial).mem.readSize .q (l.scratch.base+8) = l.state := by
    rw [byteView_read64]
    exact root
  exact o.initial_path.append (table_run o.entry cur work word).1

theorem origin : Before l i book d code (source initial) (byteView (boot initial l).mem) :=
  o.before.save o.envelope o.input o.boot_save

end Start
end Discv5.LookupStart.X86_64
