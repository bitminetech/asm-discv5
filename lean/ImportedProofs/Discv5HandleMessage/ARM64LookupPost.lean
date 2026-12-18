import ImportedProofs.Discv5HandleMessage.Recheck
import ImportedProofs.Discv5OnPong.ARM64Leaf
import ImportedProofs.Discv5HandleMessage.ARM64DecideField

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {fields : List Item} {d : SendMessage.Input} {outcome : Decision}
  {code : Address → Prop}

theorem lookup_post (entry : SaveEntry initial) (cur : Cursor initial 42 s)
    (v : l.Valid d)
    (h : Table l s.mem rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l s.mem body tag fields outcome)
    (aligned : s.sp.toNat % 16 = 0)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (mapping : OnPong.ARM64.FieldMapping (lookupState initial.pc s) (table fields) code) :
    Replay initial.pc (continuation initial) s (lookupTrace initial.pc) (lookupState initial.pc s) ∧
    Discv5.Requirements.MsgField.ARM64.Entry (lookupState initial.pc s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.ARM64.Completed (lookupState initial.pc s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.ARM64.bound ∧
      OnPong.ARM64.Returned (lookupState initial.pc s) t ∧
      t.pc = sitePC initial.pc 45 ∧
      t.readReg64 (.gpr 0) = (firstField l fields) ∧
      t.mem = (lookupState initial.pc s).mem ∧
      Table l t.mem rs body ∧ FieldPath l t.mem body tag fields outcome := by
  have called := lookup_run entry cur
  have args := lookup_args initial.pc cur.live aligned work h root
  have pre := args.enter v mapping
  obtain ⟨t,trace,run,limit,result⟩ := args.progress v mapping
  obtain ⟨ret,frame⟩ := OnPong.ARM64.field_abi links.field pre run
  have data : Table l t.mem rs body := by
    rw [frame]
    exact h
  refine ⟨called,pre,t,trace,run,limit,ret,?_,result,frame,data,path.at_return v data root⟩
  exact ret.pc

end Discv5.HandleMessage.ARM64
