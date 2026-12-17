import ImportedProofs.Discv5RequestEnd.RISCV64Pass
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

open LookupStart (Setup)

structure FindArgs (l : Layout) (initial : Machine) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (source initial)

theorem find_handoff (_o : Start p base l i book d code initial) (h : Pinned p base l code initial (sitePC base 21) s) :
    let u := node_findCall s base l.scratch.base (source initial)
    Handoff p l code s u (childPC base .node_find) (sitePC base 24) ∧
      FindArgs l initial u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold node_findCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold node_findCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold node_findCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure RemoveArgs (l : Layout) (q : Address) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some q

theorem remove_handoff (_o : Start p base l i book d code initial) (h : Located p base l code initial q (sitePC base 41) s) :
    let u := node_removeCall s base l.scratch.base q
    Handoff p l code s u (childPC base .node_remove) (sitePC base 44) ∧
      RemoveArgs l q u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold node_removeCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold node_removeCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold node_removeCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold node_removeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure SearchArgs (l : Layout) (k : Fin 4) (initial : Machine) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some (lookupArea l k).base
  second : s.regs.get? .x11 = some (source initial)

theorem search_handoff (_o : Start p base l i book d code initial) (h : Located p base l code initial (lookupArea l k).base (sitePC base 57) s) :
    let u := candidate_findCall s base (lookupArea l k).base (source initial)
    Handoff p l code s u (childPC base .candidate_find) (sitePC base 60) ∧
      SearchArgs l k initial u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold candidate_findCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold candidate_findCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold candidate_findCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold candidate_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

structure LaunchArgs (l : Layout) (k : Fin 4) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (lookupArea l k).base

theorem launch_handoff (_o : Start p base l i book d code initial) (h : Located p base l code initial (lookupArea l k).base (sitePC base 65) s) :
    let u := lookup_advanceCall s base l.scratch.base (lookupArea l k).base
    Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68) ∧
      LaunchArgs l k u := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,read_put _ _ _,?_,?_,?_,fun _ _ => rfl⟩,
    ⟨?_,?_⟩⟩
  · unfold lookup_advanceCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  ·
    unfold lookup_advanceCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold lookup_advanceCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  ·
    unfold lookup_advanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

end Discv5.RequestEnd.RISCV64
