import ImportedProofs.Discv5RequestEnd.X86_64Travel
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

theorem test_checkPeer (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 12) s)
    (arg : s.regs.r12 = (i.purpose.zeroExtend 64)) (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (checkPeerTrace initial.rip) (checkPeerState initial.rip i.purpose s) ∧
    Pinned l code initial (sitePC initial.rip (checkPeerTarget i.purpose)) (checkPeerState initial.rip i.purpose s) ∧
    (checkPeerState initial.rip i.purpose s).regs.r12 = (i.purpose.zeroExtend 64) ∧
    (byteView (checkPeerState initial.rip i.purpose s).mem) = (byteView s.mem) := by
  have path := (checkPeer_run o.entry (h.cursor o guard) arg (o.valid 39)).1
  obtain ⟨step,reg⟩ := travel_checkPeer s initial.rip i.purpose
  have pins := step.pins h (u := sitePC initial.rip (checkPeerTarget i.purpose)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_lookup (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 39) s)
    (arg : s.regs.r12 = (i.purpose.zeroExtend 64)) (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (lookupTrace initial.rip) (lookupState initial.rip i.purpose s) ∧
    Pinned l code initial (sitePC initial.rip (lookupTarget i.purpose)) (lookupState initial.rip i.purpose s) ∧
    (lookupState initial.rip i.purpose s).regs.r12 = (i.purpose.zeroExtend 64) ∧
    (byteView (lookupState initial.rip i.purpose s).mem) = (byteView s.mem) := by
  have path := (lookup_run o.entry (h.cursor o guard) arg (o.valid 60)).1
  obtain ⟨step,reg⟩ := travel_lookup s initial.rip i.purpose
  have pins := step.pins h (u := sitePC initial.rip (lookupTarget i.purpose)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_node_findResult (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 17) s)
    (arg : s.regs.rax = q) (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (node_findResultTrace initial.rip) (node_findResultState initial.rip q s) ∧
    Pinned l code initial (sitePC initial.rip (node_findResultTarget q)) (node_findResultState initial.rip q s) ∧
    (node_findResultState initial.rip q s).regs.rax = q ∧
    (byteView (node_findResultState initial.rip q s).mem) = (byteView s.mem) := by
  have path := (node_findResult_run o.entry (h.cursor o guard) arg (o.valid 60)).1
  obtain ⟨step,reg⟩ := travel_node_findResult s initial.rip q
  have pins := step.pins h (u := sitePC initial.rip (node_findResultTarget q)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_candidate_findResult (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 50) s)
    (arg : s.regs.rax = q) (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (candidate_findResultTrace initial.rip) (candidate_findResultState initial.rip q s) ∧
    Pinned l code initial (sitePC initial.rip (candidate_findResultTarget q)) (candidate_findResultState initial.rip q s) ∧
    (candidate_findResultState initial.rip q s).regs.rax = q ∧
    (byteView (candidate_findResultState initial.rip q s).mem) = (byteView s.mem) := by
  have path := (candidate_findResult_run o.entry (h.cursor o guard) arg (o.valid 57)).1
  obtain ⟨step,reg⟩ := travel_candidate_findResult s initial.rip q
  have pins := step.pins h (u := sitePC initial.rip (candidate_findResultTarget q)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_status (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.rip 21) s)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (statusTrace initial.rip) (statusState initial.rip i.success s) ∧
    Located l code initial q (sitePC initial.rip (statusTarget i.success)) (statusState initial.rip i.success s) ∧
    (byteView (statusState initial.rip i.success s).mem) = (byteView s.mem) := by
  have path := (status_run o.entry (h.toPinned.cursor o guard) (h.status.trans o.ok) (o.valid 26)).1
  obtain ⟨step,reg⟩ := travel_status s initial.rip i.success
  have pins := step.pins h.toPinned (u := sitePC initial.rip (statusTarget i.success)) rfl
  exact ⟨path,⟨pins,reg.trans h.loc⟩,step.data⟩

end Discv5.RequestEnd.X86_64
