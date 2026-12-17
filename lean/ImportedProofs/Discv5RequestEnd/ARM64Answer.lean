import ImportedProofs.Discv5RequestEnd.ARM64Inspect
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem reply_code (i : Input) : replyCode i.success = answer i := by
  simp only [replyCode,answer,beq_iff_eq]
  rfl

theorem choose_reply (o : Start l i book d code initial)
    (h : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 56) s)
    (arg : s.readReg64 (.gpr 0) = q) (guard : Guard initial s) :
    let t := selected initial.pc i.success s
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) t ∧
      Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 60) t ∧
      t.readReg64 (.gpr 0) = q ∧
      t.readReg64 (.gpr 9) = (answer i) ∧ t.mem = s.mem := by
  have path := (select_run o.entry (h.toPinned.cursor o guard) (h.status.trans o.ok)).1
  have step : Travel s (selected initial.pc i.success s) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨path,⟨step.pins h.toPinned (u := (sitePC initial.pc 60)) rfl,h.loc⟩,arg,reply_code i,step.data⟩

end Discv5.RequestEnd.ARM64
