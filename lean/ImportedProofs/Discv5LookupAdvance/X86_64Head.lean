import ImportedProofs.Discv5LookupAdvance.X86_64Pins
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

theorem Start.head (o : Start l i peers d code initial) :
    Pinned l i code initial (sitePC initial.rip (activeNext i.active)) (boot initial i) := by
  have sp := (setup_cursor initial).2.1
  refine ⟨rfl,?_,o.work,rfl,o.entry.running,fun _ _ _ => rfl,o.peer⟩
  exact (congrArg (· - 8#64) sp).trans o.sp

end Discv5.LookupAdvance.X86_64
