import ImportedProofs.Discv5OnFindNode.X86_64Audit
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

theorem enter_rule (o : Start l i d code initial) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i d code initial .field) :=
  local_step o.initial_path (by intro h; cases h) rfl

theorem field_rule (o : Start l i d code initial)
    (_guard : Guard initial (frameState initial))
    (host : FieldMapping auth (msg_fieldCall initial.rip (frameState initial)) i.query code) :
    Total (Step c) (Audit auth c) .field (frameState initial) (Inv l i d code initial .present) := by
  obtain ⟨path,entry⟩ := field_entry o trivial host
  rw [(setup_cursor initial).2.1,o.sp] at path
  obtain ⟨t,ys,run,_⟩ := (links.field.termination _ _ _ entry).1
  refine ⟨⟨_,t,.field path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | field alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    obtain ⟨pins,value,keep⟩ := field_post o entry child
    exact ⟨.field (field_handoff o) (field_args o) entry child,
      pins,unchanged_preserved keep,value⟩

theorem leave_rule (o : Start l i d code initial) (w : Inv l i d code initial .leave s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .leave) s (Inv l i d code initial .returned) := by
  obtain ⟨pin,done⟩ := w
  obtain ⟨t,path,mem,abi,_⟩ := leave o pin guard
  have same : (byteView t.mem) = (byteView s.mem) := by rw [mem]
  exact local_step path (fun _ => same) ⟨abi,by rw [same]; exact done⟩

end Discv5.OnFindNode.X86_64
