import ImportedProofs.Discv5OnFindNode.RISCV64Audit
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem enter_rule (o : Start p base l i d code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i d code initial .field) :=
  local_step o.initial_path (by intro h; cases h) rfl

theorem field_rule (o : Start p base l i d code initial)
    (guard : Guard p base initial (pushState p initial base 13))
    (host : FieldMapping p (msg_fieldCall (pushState p initial base 13) base l.scratch.base) i.query code) :
    Total (Step c) (Audit c) .field (pushState p initial base 13) (Inv p base l i d code initial .present) := by
  obtain ⟨path,entry⟩ := field_entry o guard host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.field path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | field alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨pins,value,keep⟩ := field_post o entry child
    exact ⟨.field (field_handoff o) (field_args o) entry child,
      pins,unchanged_preserved keep,value⟩

theorem leave_rule (o : Start p base l i d code initial) (w : Inv p base l i d code initial .leave s)
    (platform : ExitPlatform p initial s base) :
    Total (Step c) (Audit c) (.body .leave) s (Inv p base l i d code initial .returned) := by
  obtain ⟨pin,done⟩ := w
  obtain ⟨t,path,mem,abi,_⟩ := leave o pin platform
  have same : (ramView p t) = (ramView p s) := by unfold ramView view; rw [mem]
  exact local_step path (fun _ => same) ⟨abi,by rw [same]; exact done⟩

end Discv5.OnFindNode.RISCV64
