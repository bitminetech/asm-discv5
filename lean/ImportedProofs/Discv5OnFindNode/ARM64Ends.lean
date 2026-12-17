import ImportedProofs.Discv5OnFindNode.ARM64Audit
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

theorem enter_rule (o : Start l i d code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv l i d code initial .field) :=
  local_step o.initial_path (by intro h; cases h) rfl

theorem field_rule (o : Start l i d code initial)
    (guard : Guard initial (pushed initial 6))
    (host : FieldMapping (msg_fieldCall initial.pc (pushed initial 6)) i.query code) :
    Total (Step c) (Audit c) .field (pushed initial 6) (Inv l i d code initial .present) := by
  obtain ⟨path,entry⟩ := field_entry o guard host
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ entry).1
  refine ⟨⟨_,t,.field path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | field alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨pins,value,keep⟩ := field_post o entry child
    exact ⟨.field (field_handoff o) (field_args o) entry child,
      pins,unchanged_preserved keep,value⟩

theorem leave_rule (o : Start l i d code initial) (w : Inv l i d code initial .leave s)
    (guard : Guard initial s)
    (read : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .leave) s (Inv l i d code initial .returned) := by
  obtain ⟨pin,done⟩ := w
  obtain ⟨t,path,mem,abi,_⟩ := leave o pin guard read
  have same : t.mem = s.mem := by rw [mem]
  exact local_step path (fun _ => same) ⟨abi,by rw [same]; exact done⟩

end Discv5.OnFindNode.ARM64
