import ImportedProofs.Discv5HandleMessage.ARM64Carried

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

theorem read_field (entry : SaveEntry initial) (cur : Cursor initial 42 s)
    (v : l.Valid d)
    (h : Table l s.mem rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l s.mem body tag fields outcome)
    (aligned : s.sp.toNat % 16 = 0)
    (held : Tagged l tag s)
    (mapping : OnPong.ARM64.FieldMapping (lookupState initial.pc s) (table fields) code)
    (read : firstField l fields ≠ 0#64 → s.mem.canRead (firstField l fields) 8 = true)
    (size : firstField l fields ≠ 0#64 → s.mem.canRead (firstField l fields + 16#64) 8 = true) :
    Replay initial.pc (continuation initial) s (lookupTrace initial.pc) (lookupState initial.pc s) ∧
    Discv5.Requirements.MsgField.ARM64.Entry (lookupState initial.pc s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.ARM64.Completed (lookupState initial.pc s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.ARM64.bound ∧
      OnPong.ARM64.Returned (lookupState initial.pc s) t ∧
      t.pc = sitePC initial.pc 45 ∧
      t.readReg64 (.gpr 0) = (firstField l fields) ∧
      ∃ u xs, Replay initial.pc (continuation initial) t xs u ∧ xs.length ≤ 8 ∧
        u.mem = (lookupState initial.pc s).mem ∧
        Retained l s.mem u.mem ∧ Carried s u ∧ Tagged l tag u ∧
        Table l u.mem rs body ∧
        ((Cursor initial 82 u ∧
        ((outcome = .missing ∧ xs = missingIdTrace initial.pc) ∨
         (outcome = .nested ∧ xs = kindTrace initial.pc (firstField l fields)) ∨
         (outcome = .oversized ∧ xs = fieldTrace initial.pc (firstField l fields)))) ∨
       (Cursor initial 53 u ∧ xs = fieldTrace initial.pc (firstField l fields) ∧
        ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l u.mem (firstField l fields) body id ∧ id.size ≤ 8 ∧
          u.readReg64 (.gpr 23) = (firstField l fields) ∧
          u.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)) := by
  obtain ⟨call,pre,t,events,run,bound,ret,pc,value,mem,data,choice⟩ :=
    lookup_post entry cur v h root path aligned held.work mapping
  have first := lookup_carried ret
  have here : Cursor initial 45 t := by
    refine ⟨pc,ret.running,?_⟩
    rw [mem]
    exact cur.image
  have eq : t.mem = s.mem := mem
  rw [← eq] at read size
  obtain ⟨u,xs,steps,ticks,same,branch,decision⟩ :=
    decide_field entry here value choice read size
  have frame := first.trans (field_carried branch)
  have tableAt : Table l u.mem rs body := by
    rw [same]
    exact data
  have stable : Retained l s.mem u.mem := by
    rw [same,mem]
    exact retained_of_bytes v (fun _ _ => rfl)
  exact ⟨call,pre,t,events,run,bound,ret,pc,value,u,xs,steps,ticks,same.trans mem,stable,
    frame,frame.tagged held,tableAt,decision⟩

end Discv5.HandleMessage.ARM64
