import ImportedProofs.Discv5RequestEnd.X86_64Guard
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

theorem Start.origin (o : Start l i book d code initial) :
    ∃ r, Before l i book d code r (byteView (first initial).mem) := by
  obtain ⟨r,h⟩ := o.before
  exact ⟨r,h.keep (o.save.same o.space)⟩

theorem Start.head (o : Start l i book d code initial) :
    Pinned l code initial (sitePC initial.rip 10) (first initial) := by
  have sp := (setup_cursor initial).2.1
  exact ⟨rfl,sp.trans o.sp,o.work,rfl,o.entry.running,fun _ _ => rfl,rfl,rfl⟩

end Discv5.RequestEnd.X86_64
