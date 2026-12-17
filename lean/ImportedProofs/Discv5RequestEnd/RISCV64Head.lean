import ImportedProofs.Discv5RequestEnd.RISCV64Guard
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

theorem initial_known (o : Start p base l i book d code initial) : Known (pushState p initial base 13) := by
  intro k hk
  have cases' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨w,reg⟩ := o.entry.saved 0 (by decide)
    exact ⟨w,(push_preserves p initial base .x1 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 1 (by decide)
    exact ⟨w,(push_preserves p initial base .x8 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 2 (by decide)
    exact ⟨w,(push_preserves p initial base .x9 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 3 (by decide)
    exact ⟨w,(push_preserves p initial base .x18 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 4 (by decide)
    exact ⟨w,(push_preserves p initial base .x19 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 5 (by decide)
    exact ⟨w,(push_preserves p initial base .x20 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 6 (by decide)
    exact ⟨w,(push_preserves p initial base .x21 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 7 (by decide)
    exact ⟨w,(push_preserves p initial base .x22 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 8 (by decide)
    exact ⟨w,(push_preserves p initial base .x23 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 9 (by decide)
    exact ⟨w,(push_preserves p initial base .x24 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 10 (by decide)
    exact ⟨w,(push_preserves p initial base .x25 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 11 (by decide)
    exact ⟨w,(push_preserves p initial base .x26 (by decide) (by decide) (by decide) 13).trans reg⟩
  · obtain ⟨w,reg⟩ := o.entry.saved 12 (by decide)
    exact ⟨w,(push_preserves p initial base .x27 (by decide) (by decide) (by decide) 13).trans reg⟩

theorem Start.origin (o : Start p base l i book d code initial) :
    ∃ r, Before l i book d code r (ramView p (first p base initial l)) := by
  obtain ⟨r,h⟩ := o.before
  exact ⟨r,h.keep (o.save.same o.space)⟩

theorem Start.head (o : Start p base l i book d code initial) :
    Pinned p base l code initial (sitePC base 17) (first p base initial l) := by
  refine ⟨read_put _ _ _,?_,?_,?_,?_,fun _ _ => rfl,?_,?_⟩
  · simp only [first,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  · simp only [first,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold fixedRegs
    apply Prod.ext
    · simp only [first,setupCall]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact push_preserves p initial base .x3 (by decide) (by decide) (by decide) 13
    · simp only [first,setupCall]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact push_preserves p initial base .x4 (by decide) (by decide) (by decide) 13
  · unfold first setupCall
    iterate 3 refine Known.advance ?_ _ _ _
    exact initial_known o
  · simp only [first,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · simp only [first,setupCall]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

theorem Start.atFirst (o : Start p base l i book d code initial) :
    Ready p (first p base initial l) base (link initial) := by
  have args := (setup_call o.region (setup_cursor p initial base).1
    ((setup_cursor p initial base).2.2.2.1.trans o.work)
    ((push_preserves p initial base .x11 (by decide) (by decide) (by decide) 13).trans o.peer)
    ((push_preserves p initial base .x12 (by decide) (by decide) (by decide) 13).trans o.success)).2
  exact o.region _ args rfl

end Discv5.RequestEnd.RISCV64
