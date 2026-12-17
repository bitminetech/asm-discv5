import ImportedProofs.Discv5LookupStart.RISCV64Travel
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem read_active (_o : Start p base l i book d code initial)
    (h : Search p base l code initial k.val (sitePC base 21) s)
    (flag : (ramView p s).read64 ((lookupArea l k).base+32) = (i.active k))
    (guard : Guard p base initial s) (grant : WordRead p (put s .nextPC (fallPC base 21)) ((lookupArea l k).base+32)) :
    let t := activeState base (i.active k) s
    BodyReplay base (link initial) s (activeTrace base (lookupArea l k).base) t ∧
      Search p base l code initial k.val (sitePC base (activeNext (i.active k))) t ∧
      (ramView p t) = (ramView p s) := by
  have word : mappedBytes (view p s) ((lookupArea l k).base+32#64) 8 = (i.active k) := by
    rw [← view_word]
    exact flag
  have path := (active_run guard h.pc h.loc grant word).1
  obtain ⟨move,loc,count⟩ := travel_activeState s base (i.active k)
  have pins := move.pins h.toPinned (u := sitePC base (activeNext (i.active k))) (read_put _ _ _)
  exact ⟨path,⟨pins,loc.trans h.loc,count.trans h.count⟩,move.data p⟩

theorem read_marker (_o : Start p base l i book d code initial)
    (h : Scan p base l code initial k n (sitePC base 45) s)
    (flag : (ramView p s).read8 ((memberArea l n).base+104) = (i.nodes n).marker)
    (guard : Guard p base initial s) (grant : ByteRead p (put s .nextPC (fallPC base 45)) ((memberArea l n).base+104)) :
    let t := marked base (i.nodes n).marker s
    BodyReplay base (link initial) s (markerTrace base (memberArea l n).base) t ∧
      Scan p base l code initial k n (sitePC base (markerTarget (i.nodes n).marker)) t ∧
      (ramView p t) = (ramView p s) := by
  have word : mappedBytes (view p s) ((memberArea l n).base+104#64) 1 = (i.nodes n).marker := by
    exact flag
  have path := (marker_run guard h.pc h.node grant word).1
  obtain ⟨move,loc,node,count⟩ := travel_marked s base (i.nodes n).marker
  have pins := move.pins h.toPinned (u := sitePC base (markerTarget (i.nodes n).marker)) (read_put _ _ _)
  exact ⟨path,⟨⟨pins,loc.trans h.loc⟩,node.trans h.node,count.trans h.count⟩,move.data p⟩

end Discv5.LookupStart.RISCV64
