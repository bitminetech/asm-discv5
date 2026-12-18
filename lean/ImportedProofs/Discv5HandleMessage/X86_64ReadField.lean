import ImportedProofs.Discv5HandleMessage.X86_64Carried

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {fields : List Item} {d : SendMessage.Input} {outcome : Decision}
  {code : Address → Prop} {auth : MsgFinish.X86_64.Authority}

theorem read_field (entry : SaveEntry initial) (cur : Cursor initial 33 s)
    (v : l.Valid d)
    (h : Table l (byteView s.mem) rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l (byteView s.mem) body tag fields outcome)
    (aligned : (s.regs.rsp-8#64).toNat % 16 = 8) (direction : s.flags.df = false)
    (valid : (Crypto.Baseline.Region.mk (s.regs.rsp-8#64) 8).Valid)
    (sep : ∀ k < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 k))
    (held : Tagged l tag s)
    (dest : canonical (childPC initial.rip .msg_field) = true)
    (mapping : OnPong.X86_64.FieldMapping auth (lookupState initial.rip s) (table fields) code)
    (outside : ∀ k < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 k))
    (image : ImageLoaded initial.rip (lookupState initial.rip s).mem)
    (exit : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (lookupTrace initial.rip s.regs.rsp) (lookupState initial.rip s) ∧
    Discv5.Requirements.MsgField.X86_64.Entry (OnPong.X86_64.fieldAuthority auth) (lookupState initial.rip s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.X86_64.Completed (lookupState initial.rip s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.X86_64.bound ∧
      OnPong.X86_64.Returned (lookupState initial.rip s) t ∧
      t.rip = sitePC initial.rip 36 ∧
      t.regs.rax = (firstField l fields) ∧
      ∃ u xs, Replay initial.rip (continuation initial) t xs u ∧ xs.length ≤ 8 ∧
        u.mem = (lookupState initial.rip s).mem ∧
        Retained l (byteView s.mem) (byteView u.mem) ∧ Carried s u ∧ Tagged l tag u ∧
        Table l (byteView u.mem) rs body ∧
        ((Cursor initial 71 u ∧
        ((outcome = .missing ∧ xs = missingIdTrace initial.rip) ∨
         (outcome = .nested ∧ xs = kindTrace initial.rip (firstField l fields)) ∨
         (outcome = .oversized ∧ xs = fieldTrace initial.rip (firstField l fields)))) ∨
       (Cursor initial 44 u ∧ xs = fieldTrace initial.rip (firstField l fields) ∧
        ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l (byteView u.mem) (firstField l fields) body id ∧ id.size ≤ 8 ∧
          u.regs.r14 = (firstField l fields) ∧
          u.regs.rbp = BitVec.ofNat 64 id.size)) := by
  obtain ⟨call,pre,t,events,run,bound,ret,pc,value,mem,data,choice⟩ :=
    lookup_post entry cur v h root path aligned direction valid sep held.work dest mapping
  have first := lookup_carried ret
  have here : Cursor initial 36 t := by
    refine ⟨pc,ret.running,?_⟩
    rw [mem]
    exact image
  obtain ⟨u,xs,steps,ticks,same,branch,decision⟩ :=
    decide_field entry here value choice exit
  have frame := first.trans (field_carried branch)
  have tableAt : Table l (byteView u.mem) rs body := by
    rw [same]
    exact data
  have stable : Retained l (byteView s.mem) (byteView u.mem) := by
    rw [same,mem]
    exact hold_link v s.mem _ (sitePC initial.rip 36) outside
  exact ⟨call,pre,t,events,run,bound,ret,pc,value,u,xs,steps,ticks,same.trans mem,stable,
    frame,frame.tagged held,tableAt,decision⟩

end Discv5.HandleMessage.X86_64
