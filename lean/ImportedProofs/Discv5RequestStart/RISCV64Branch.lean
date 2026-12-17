import ImportedProofs.Discv5RequestStart.RISCV64Progress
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

variable {c : Driver p base l i a code initial}

theorem found_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.stored j) s) (guard : Guard p base initial s)
    (host : ExitPlatform p initial (found base (record l j.val).base s) base) :
    Total (Step c) (Audit c) (.body .found) s (Inv p base l i a code initial (.done)) := by
  obtain ⟨h,r,u,choice,receipt⟩ := w
  have d : Delivered l a i j code (ramView p (boot p base initial l a)) r u (ramView p s) := by
    rw [Delivered,packet,o.origin.wire]
    exact receipt
  have selected := o.origin.vacant.trans choice.chosen
  have out := allocate o.origin
    (RequestStart.finish o.space o.data.ok selected choice.installed d)
  obtain ⟨v,path,mem,abi,res⟩ := found_exit o h guard host
  apply local_step path
  · rw [mem]
    exact ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
  refine ⟨abi,?_,?_⟩
  · rw [reference,choice.chosen]; exact res
  · rw [mem]; exact .inr ⟨j,out⟩


end Discv5.RequestStart.RISCV64
