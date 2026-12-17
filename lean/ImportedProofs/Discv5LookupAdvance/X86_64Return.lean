import ImportedProofs.Discv5LookupAdvance.X86_64Recover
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

open PacketEncode (SameBytes)

structure Returned (initial t : Cpu) : Prop where
  pc : t.rip = continuation initial
  sp : t.regs.rsp = initial.regs.rsp + 8#64
  running : t.ms = none
  saved : Discv5.NodeAdd.X86_64.Nonvolatile initial t
  fixed : fixedRegs t = fixedRegs initial

theorem leave (o : Start l i peers d code initial) (e : Pinned l i code initial (sitePC initial.rip 67) t)
    (guard : Guard initial t) :
    ∃ v, Replay initial.rip (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.rax = t.regs.rax := by
  have loaded := o.loaded (e.text o)
  obtain ⟨words,link⟩ := restore_frame o e.frame
  have top : t.regs.rsp = (stack initial).base := by
    rw [e.slot_base o,o.parent]
  have cur := e.cursor o guard
  obtain ⟨v,path,pc,sp',live,mem,res,regs,machine⟩ := finish o.entry cur top words o.back link
  have platform' := PacketEncode.X86_64.platform_of_kept machine
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

end Discv5.LookupAdvance.X86_64
