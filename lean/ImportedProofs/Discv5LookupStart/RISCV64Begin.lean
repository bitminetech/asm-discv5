import ImportedProofs.Discv5LookupStart.RISCV64Activate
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

theorem begin_nodes (_o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 40) s)
    (data : Scanned l i book d (reserve l code) k 0 (ramView p s))
    (guard : Guard p base initial s)
    (read : WordRead p (put s .nextPC (fallPC base 40)) (l.scratch.base+8#64)) :
    let t := nodes base l.state s
    BodyReplay base (link initial) s (nodesTrace base l.scratch.base) t ∧
      Scan p base l code initial k 0 (sitePC base 45) t ∧ Scanned l i book d (reserve l code) k 0 (ramView p t) := by
  have root := data.state.data.state
  rw [view_word] at root
  have path := (nodes_run guard h.pc h.work read root).1
  obtain ⟨move,loc⟩ := travel_nodes s base l.state
  have pins := move.pins h.toPinned (u := (sitePC base 45)) (read_put _ _ _)
  refine ⟨path,⟨⟨pins,loc.trans h.loc⟩,?_,?_⟩,data⟩
  ·
    unfold nodes
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold nodes
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    rfl

end Discv5.LookupStart.RISCV64
