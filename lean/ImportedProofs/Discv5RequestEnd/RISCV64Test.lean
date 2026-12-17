import ImportedProofs.Discv5RequestEnd.RISCV64Travel
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem test_checkPeer (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 19) s)
    (arg : s.regs.get? .x19 = some (i.purpose.zeroExtend 64)) (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (checkPeerTrace base) (checkPeerState base i.purpose s) ∧
    Pinned p base l code initial (sitePC base (checkPeerTarget i.purpose)) (checkPeerState base i.purpose s) ∧
    (checkPeerState base i.purpose s).regs.get? .x19 = some (i.purpose.zeroExtend 64) ∧
    (ramView p (checkPeerState base i.purpose s)) = (ramView p s) := by
  have path := (checkPeer_run guard h.pc arg).1
  obtain ⟨step,reg⟩ := travel_checkPeer s base i.purpose
  have pins := step.pins h (u := sitePC base (checkPeerTarget i.purpose)) (read_put _ _ _)
  exact ⟨path,pins,reg.trans arg,step.data p⟩

theorem test_lookup (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 45) s)
    (arg : s.regs.get? .x19 = some (i.purpose.zeroExtend 64)) (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (lookupTrace base) (lookupState base i.purpose s) ∧
    Pinned p base l code initial (sitePC base (lookupTarget i.purpose)) (lookupState base i.purpose s) ∧
    (lookupState base i.purpose s).regs.get? .x19 = some (i.purpose.zeroExtend 64) ∧
    (ramView p (lookupState base i.purpose s)) = (ramView p s) := by
  have path := (lookup_run guard h.pc arg).1
  obtain ⟨step,reg⟩ := travel_lookup s base i.purpose
  have pins := step.pins h (u := sitePC base (lookupTarget i.purpose)) (read_put _ _ _)
  exact ⟨path,pins,reg.trans arg,step.data p⟩

theorem test_node_findResult (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 24) s)
    (arg : s.regs.get? .x10 = some q) (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (node_findResultTrace base) (node_findResultState base q s) ∧
    Pinned p base l code initial (sitePC base (node_findResultTarget q)) (node_findResultState base q s) ∧
    (node_findResultState base q s).regs.get? .x10 = some q ∧
    (ramView p (node_findResultState base q s)) = (ramView p s) := by
  have path := (node_findResult_run guard h.pc arg).1
  obtain ⟨step,reg⟩ := travel_node_findResult s base q
  have pins := step.pins h (u := sitePC base (node_findResultTarget q)) (read_put _ _ _)
  exact ⟨path,pins,reg.trans arg,step.data p⟩

theorem test_candidate_findResult (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 60) s)
    (arg : s.regs.get? .x10 = some q) (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (candidate_findResultTrace base) (candidate_findResultState base q s) ∧
    Pinned p base l code initial (sitePC base (candidate_findResultTarget q)) (candidate_findResultState base q s) ∧
    (candidate_findResultState base q s).regs.get? .x10 = some q ∧
    (ramView p (candidate_findResultState base q s)) = (ramView p s) := by
  have path := (candidate_findResult_run guard h.pc arg).1
  obtain ⟨step,reg⟩ := travel_candidate_findResult s base q
  have pins := step.pins h (u := sitePC base (candidate_findResultTarget q)) (read_put _ _ _)
  exact ⟨path,pins,reg.trans arg,step.data p⟩

theorem test_status (o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 27) s)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (statusTrace base) (statusState base i.success s) ∧
    Located p base l code initial q (sitePC base (statusTarget i.success)) (statusState base i.success s) ∧
    (ramView p (statusState base i.success s)) = (ramView p s) := by
  have path := (status_run guard h.pc (h.status.trans (congrArg some o.ok))).1
  obtain ⟨step,reg⟩ := travel_status s base i.success
  have pins := step.pins h.toPinned (u := sitePC base (statusTarget i.success)) (read_put _ _ _)
  exact ⟨path,⟨pins,reg.trans h.loc⟩,step.data p⟩

end Discv5.RequestEnd.RISCV64
