import ImportedProofs.Discv5RequestStart.RISCV64Pins
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

theorem initial_known (o : Start p base l i a code initial) : Known (pushState p initial base 13) := by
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

theorem boot_known (o : Start p base l i a code initial) : Known (boot p base initial l a) := by
  unfold boot first table setupCall
  iterate 10 refine Known.advance ?_ _ _ _
  exact initial_known o

theorem Start.head (o : Start p base l i a code initial) :
    Searching p base l a code initial 0 (sitePC base 24) (boot p base initial l a) := by
  refine ⟨⟨?_,?_,?_,?_,?_,boot_known o,fun _ _ => rfl,?_,?_,?_,?_⟩,?_⟩
  · exact read_put _ _ _
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold fixedRegs
    apply Prod.ext
    · simp only [boot,first,table,setupCall]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact push_preserves p initial base .x3 (by decide) (by decide) (by decide) 13
    · simp only [boot,first,table,setupCall]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact push_preserves p initial base .x4 (by decide) (by decide) (by decide) 13
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · simp only [boot,first,table,setupCall]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · simp only [boot,first,table,setupCall]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    rfl

end Discv5.RequestStart.RISCV64
