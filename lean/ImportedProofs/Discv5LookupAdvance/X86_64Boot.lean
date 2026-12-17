import ImportedProofs.Discv5LookupAdvance.X86_64Start
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def boot (initial : Cpu) (i : Input) :=
  activeState initial.rip i.active (first initial)

namespace Start
variable (o : Start l i peers d code initial)
include o

theorem space : Space l d (loan l code) := o.state.space

theorem boot_save : SaveFrame l code (byteView initial.mem) (byteView (boot initial i).mem) := o.save

theorem path : Replay initial.rip (continuation initial) initial (startTrace initial l i) (boot initial i) := by
  have stable := ((o.save.same o.space).state o.space.valid).inside (lookup_inside o.space.valid i.lookup)
  have flag := (stable.word 32 (by change 32+8 ≤ 1848; decide)).trans o.flag
  have cur : Cursor initial 9 (first initial) :=
    ⟨rfl,o.entry.running,afterPush_image o.entry 6 (by decide)⟩
  have work : (first initial).regs.rbx = (lookupArea l i.lookup).base := o.peer
  have word : (first initial).mem.readSize .q ((lookupArea l i.lookup).base+32) = i.active := by
    rw [byteView_read64]
    exact flag
  exact o.initial_path.append (active_run o.entry cur work word (o.valid 67)).1

theorem origin (onFlag : i.active ≠ 0) :
    Round l i peers (byteView initial.mem) d code (beginSearch i) 0 (byteView (boot initial i).mem) :=
  Round.start o.state (o.live onFlag) o.boot_save

theorem idle (off : i.active = 0) :
    Outcome l i peers d code (byteView initial.mem) (byteView (boot initial i).mem) (reference i) := by
  rw [reference,if_pos off]
  exact .idle (o.boot_save.same o.space)

end Start
end Discv5.LookupAdvance.X86_64
