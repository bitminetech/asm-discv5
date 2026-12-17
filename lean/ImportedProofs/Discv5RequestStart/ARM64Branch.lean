import ImportedProofs.Discv5RequestStart.ARM64Progress
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem found_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.stored j) s) (guard : Guard initial s)
    (host : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .found) s (Inv l i a code initial (.done)) := by
  obtain ⟨h,r,u,choice,receipt⟩ := w
  have d : Delivered l a i j code (boot initial l).mem r u s.mem := by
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


end Discv5.RequestStart.ARM64
