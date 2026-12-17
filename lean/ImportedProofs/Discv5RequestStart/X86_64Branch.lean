import ImportedProofs.Discv5RequestStart.X86_64Progress
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem found_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.stored j) s) (guard : Guard initial s)
    (host : True) :
    Total (Step c) (Audit auth c) (.body .found) s (Inv l i a code initial (.done)) := by
  obtain ⟨h,r,u,choice,receipt⟩ := w
  have d : Delivered l a i j code (byteView (boot initial l).mem) r u (byteView s.mem) := by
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


end Discv5.RequestStart.X86_64
