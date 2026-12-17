import ImportedProofs.Discv5LookupAdvance.RISCV64Divide
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def atCount (base : Address) (l : Layout) (i : Input) (s : Machine) :=
  indexed base (lookupArea l i.lookup).base (l.state + 238000) (table base l.state s)

def countingTrace (base : Address) (l : Layout) :=
  tableTrace base l.scratch.base ++ indexTrace base

theorem index_begin (o : Start p base l i peers d code initial) (h : Pinned p base l i code initial (sitePC base 18) s)
    (guard : Guard p base initial s)
    (save : SaveFrame l code (ramView p initial) (ramView p s))
    (grant : WordRead p (put s .nextPC (fallPC base 18)) (l.scratch.base+8#64)) :
    let t := atCount base l i s
    BodyReplay base (link initial) s (countingTrace base l) t ∧ Counting p base l i code initial 0 0 t ∧
      SaveFrame l code (ramView p initial) (ramView p t) := by
  have core := ((save.same o.space).next o.state).data
  have word : mappedBytes (view p s) (l.scratch.base+8#64) 8 = l.state := by
    rw [← view_word]
    exact core.state
  obtain ⟨first,kt⟩ := table_run guard h.pc h.work grant word
  let u := table base l.state s
  have look : u.regs.get? .x9 = some (lookupArea l i.lookup).base := by
    unfold u table
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.lookup
  have beginReg : u.regs.get? .x5 = some (l.state + 238000) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have cg : Guard p base initial u := fun t k m => guard t (kt.trans k) m
  have second := index_run cg (read_put _ _ _) look beginReg
  refine ⟨first.append second.1,⟨⟨⟨read_put _ _ _,?_,?_,?_,?_,h.frame,?_⟩,?_⟩,?_,?_⟩,save⟩
  · unfold atCount indexed table
    iterate 9 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold atCount indexed table
    iterate 9 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · apply Eq.trans _ h.fixed
    unfold atCount indexed table fixedRegs
    iterate 18 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · unfold atCount indexed table
    iterate 9 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold atCount indexed
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact look
  · unfold atCount indexed
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put,slot_quotient]
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · unfold atCount indexed
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Discv5.LookupAdvance.RISCV64
