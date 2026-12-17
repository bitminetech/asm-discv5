import ImportedProofs.Discv5RequestEnd.X86_64Inspect
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem reply_code (i : Input) : replyCode i.success = answer i := by
  simp only [replyCode,answer,beq_iff_eq]
  rfl

theorem choose_reply (o : Start l i book d code initial)
    (h : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 52) s)
    (arg : s.regs.rax = q) (guard : Guard initial s) :
    let t := selected initial.rip i.success s
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) t ∧
      Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 56) t ∧
      t.regs.rax = q ∧
      t.regs.rcx = (answer i) ∧ (byteView t.mem) = (byteView s.mem) := by
  have path := (select_run o.entry (h.toPinned.cursor o guard) (h.status.trans o.ok)).1
  have step : Travel s (selected initial.rip i.success s) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨step.pins h.toPinned (u := (sitePC initial.rip 56)) rfl,h.loc⟩,arg,reply_code i,step.data⟩

end Discv5.RequestEnd.X86_64
