import ImportedProofs.Discv5OnNodes.RISCV64Invariant

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

theorem initial_known (o : Start p base l i d code initial) : Known (pushState p initial base 13) := by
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

theorem enter_rule (o : Start p base l i d code initial)
    (region : Guard p base initial (pushState p initial base 13)) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i d code initial .idSize) := by
  have pc := (setup_cursor p initial base).1
  have arg := (setup_cursor p initial base).2.2.2.1.trans o.work
  have path := o.initial_path.append (setup_call region pc arg).1
  refine local_step path (by intro e; cases e) ⟨⟨read_put _ _ _,?_,?_,?_,?_,fun _ _ => rfl⟩,
    o.save.same o.envelope,?_⟩
  · unfold setupCall
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  · unfold setupCall
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold fixedRegs
    apply Prod.ext
    · simp only [setupCall]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact push_preserves p initial base .x3 (by decide) (by decide) (by decide) 13
    · simp only [setupCall]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact push_preserves p initial base .x4 (by decide) (by decide) (by decide) 13
  · exact (initial_known o).advance _ _ _
  · unfold setupCall
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg

theorem leave_rule (o : Start p base l i d code initial) (w : Inv p base l i d code initial .leave s)
    (platform : ExitPlatform p initial s base) :
    Total (Step c) (Audit c) (.body .leave) s (Inv p base l i d code initial .returned) := by
  obtain ⟨pin,done⟩ := w
  obtain ⟨t,path,mem,abi,_⟩ := leave o pin platform
  have same : (ramView p t) = (ramView p s) := by unfold ramView view; rw [mem]
  exact local_step path (fun _ => same) ⟨abi,by rw [same]; exact done⟩

end Discv5.OnNodes.RISCV64
