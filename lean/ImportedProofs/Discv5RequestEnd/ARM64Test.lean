import ImportedProofs.Discv5RequestEnd.ARM64Travel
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

theorem test_checkPeer (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 12) s)
    (arg : s.readReg64 (.gpr 21) = (i.purpose.zeroExtend 64)) (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (checkPeerTrace initial.pc) (checkPeerState initial.pc i.purpose s) ∧
    Pinned l code initial (sitePC initial.pc (checkPeerTarget i.purpose)) (checkPeerState initial.pc i.purpose s) ∧
    (checkPeerState initial.pc i.purpose s).readReg64 (.gpr 21) = (i.purpose.zeroExtend 64) ∧
    (checkPeerState initial.pc i.purpose s).mem = s.mem := by
  have path := (checkPeer_run o.entry (h.cursor o guard) arg).1
  obtain ⟨step,reg⟩ := travel_checkPeer s initial.pc i.purpose
  have pins := step.pins h (u := sitePC initial.pc (checkPeerTarget i.purpose)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_lookup (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 38) s)
    (arg : s.readReg64 (.gpr 21) = (i.purpose.zeroExtend 64)) (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (lookupTrace initial.pc) (lookupState initial.pc i.purpose s) ∧
    Pinned l code initial (sitePC initial.pc (lookupTarget i.purpose)) (lookupState initial.pc i.purpose s) ∧
    (lookupState initial.pc i.purpose s).readReg64 (.gpr 21) = (i.purpose.zeroExtend 64) ∧
    (lookupState initial.pc i.purpose s).mem = s.mem := by
  have path := (lookup_run o.entry (h.cursor o guard) arg).1
  obtain ⟨step,reg⟩ := travel_lookup s initial.pc i.purpose
  have pins := step.pins h (u := sitePC initial.pc (lookupTarget i.purpose)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_node_findResult (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 17) s)
    (arg : s.readReg64 (.gpr 0) = q) (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (node_findResultTrace initial.pc) (node_findResultState initial.pc q s) ∧
    Pinned l code initial (sitePC initial.pc (node_findResultTarget q)) (node_findResultState initial.pc q s) ∧
    (node_findResultState initial.pc q s).readReg64 (.gpr 0) = q ∧
    (node_findResultState initial.pc q s).mem = s.mem := by
  have path := (node_findResult_run o.entry (h.cursor o guard) arg).1
  obtain ⟨step,reg⟩ := travel_node_findResult s initial.pc q
  have pins := step.pins h (u := sitePC initial.pc (node_findResultTarget q)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_candidate_findResult (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 55) s)
    (arg : s.readReg64 (.gpr 0) = q) (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (candidate_findResultTrace initial.pc) (candidate_findResultState initial.pc q s) ∧
    Pinned l code initial (sitePC initial.pc (candidate_findResultTarget q)) (candidate_findResultState initial.pc q s) ∧
    (candidate_findResultState initial.pc q s).readReg64 (.gpr 0) = q ∧
    (candidate_findResultState initial.pc q s).mem = s.mem := by
  have path := (candidate_findResult_run o.entry (h.cursor o guard) arg).1
  obtain ⟨step,reg⟩ := travel_candidate_findResult s initial.pc q
  have pins := step.pins h (u := sitePC initial.pc (candidate_findResultTarget q)) rfl
  exact ⟨path,pins,reg.trans arg,step.data⟩

theorem test_status (o : Start l i book d code initial)
    (h : Located l code initial q (sitePC initial.pc 20) s)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (statusTrace initial.pc) (statusState initial.pc i.success s) ∧
    Located l code initial q (sitePC initial.pc (statusTarget i.success)) (statusState initial.pc i.success s) ∧
    (statusState initial.pc i.success s).mem = s.mem := by
  have path := (status_run o.entry (h.toPinned.cursor o guard) (h.status.trans o.ok)).1
  obtain ⟨step,reg⟩ := travel_status s initial.pc i.success
  have pins := step.pins h.toPinned (u := sitePC initial.pc (statusTarget i.success)) rfl
  exact ⟨path,⟨pins,reg.trans h.loc⟩,step.data⟩

end Discv5.RequestEnd.ARM64
