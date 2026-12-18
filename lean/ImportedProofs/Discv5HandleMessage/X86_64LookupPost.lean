import ImportedProofs.Discv5HandleMessage.Recheck
import ImportedProofs.Discv5OnPong.X86_64Leaf
import ImportedProofs.Discv5HandleMessage.X86_64DecideField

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

theorem lookup_post (entry : SaveEntry initial) (cur : Cursor initial 33 s)
    (v : l.Valid d)
    (h : Table l (byteView s.mem) rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l (byteView s.mem) body tag fields outcome)
    (aligned : (s.regs.rsp-8#64).toNat % 16 = 8) (direction : s.flags.df = false)
    (valid : (Crypto.Baseline.Region.mk (s.regs.rsp-8#64) 8).Valid)
    (sep : ∀ k < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 k))
    (work : s.regs.r15 = l.scratch.base)
    (dest : canonical (childPC initial.rip .msg_field) = true)
    (mapping : OnPong.X86_64.FieldMapping auth (lookupState initial.rip s) (table fields) code) :
    Replay initial.rip (continuation initial) s (lookupTrace initial.rip s.regs.rsp) (lookupState initial.rip s) ∧
    Discv5.Requirements.MsgField.X86_64.Entry (OnPong.X86_64.fieldAuthority auth) (lookupState initial.rip s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.X86_64.Completed (lookupState initial.rip s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.X86_64.bound ∧
      OnPong.X86_64.Returned (lookupState initial.rip s) t ∧
      t.rip = sitePC initial.rip 36 ∧
      t.regs.rax = (firstField l fields) ∧
      t.mem = (lookupState initial.rip s).mem ∧
      Table l (byteView t.mem) rs body ∧ FieldPath l (byteView t.mem) body tag fields outcome := by
  have called := lookup_run entry cur dest
  have args := lookup_args initial.rip v cur.live aligned direction valid sep work h root
  have pre := args.enter v mapping
  obtain ⟨t,trace,run,limit,result⟩ := args.progress v mapping
  obtain ⟨ret,frame⟩ := OnPong.X86_64.field_abi links.field pre run
  have data : Table l (byteView t.mem) rs body := by
    rw [frame]
    exact table_push v h sep (sitePC initial.rip 36)
  refine ⟨called,pre,t,trace,run,limit,ret,?_,result,frame,data,path.at_return v data root⟩
  exact ret.pc.trans (Bucket.X86_64.read_write_word s.mem (s.regs.rsp-8#64) (sitePC initial.rip 36))

end Discv5.HandleMessage.X86_64
