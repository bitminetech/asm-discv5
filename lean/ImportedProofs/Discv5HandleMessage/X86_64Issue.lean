import ImportedProofs.Discv5HandleMessage.SourceFacts
import ImportedProofs.Discv5HandleMessage.X86_64Recovery

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {outcome : Decision} {fields : List Item} {rs : Array Record}

open OnPong.X86_64 (CopyArgs Returned)

structure Issued (initial : Cpu) (payload : Bool) (dst src : Word) (n : Nat) (s : Cpu) : Prop where
  args : CopyArgs dst src n s
  pc : s.rip = (childPC initial.rip .copy)
  sp : s.regs.rsp = (stack initial).base-8#64
  back : Copy.X86_64.continuation s = sitePC initial.rip (if payload then 23 else 51)

structure Queried (initial : Cpu) (l : Layout) (fields : List Item) (s : Cpu) : Prop where
  args : FieldArgs l (table fields) 0 s
  pc : s.rip = (childPC initial.rip .msg_field)
  sp : s.regs.rsp = (stack initial).base-8#64
  back : Discv5.Requirements.MsgField.X86_64.link s = sitePC initial.rip 36

theorem queried (here : Station l code initial s) (o : Origin auth l code d initial plaintext offset)
    (pc : Cursor initial 33 s) (held : Tagged l tag s)
    (data : Table l (byteView s.mem) rs body) (root : itemAt rs body 0 = .list fields) :
    Queried initial l fields (lookupState initial.rip s) := by
  obtain ⟨align,valid,sep,_,_⟩ := here.slot o
  have args := lookup_args initial.rip o.valid pc.live align (here.direction o) valid sep held.work data root
  exact ⟨args,rfl,congrArg (· - 8#64) here.stack,
    Bucket.X86_64.read_write_word s.mem (s.regs.rsp-8#64) _⟩

theorem payload_issued (post : Station l code initial t)
    (pc : Cursor initial 23 t)
    (ret : Returned (payloadCall initial.rip l s body offset tag) t)
    (work : s.regs.rdi = l.scratch.base) (small : body.size ≤ 1279) :
    Issued initial true ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall initial.rip l s body offset tag) := by
  have inputs := begin_body (s := s) (l := l) initial.rip body.size offset tag work
  have args : CopyArgs ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall initial.rip l s body offset tag) :=
    body_args (body := body) initial.rip small inputs.out inputs.src inputs.count
  have sp := congrArg (· - 8#64) (ret.sp.symm.trans post.stack)
  simp only [BitVec.add_sub_cancel] at sp
  exact ⟨args,rfl,sp,ret.pc.symm.trans pc.pc⟩

theorem identifier_issued {q : Word} (post : Station l code initial t)
    (pc : Cursor initial 51 t)
    (ret : Returned (identifierCall initial.rip l s q id) t)
    (held : Tagged l tag s) (len : s.regs.rbp = BitVec.ofNat 64 id.size)
    (small : id.size ≤ 8) :
    Issued initial false (l.scratch.base+64) (OnPong.addr l (byteView s.mem) q) id.size (identifierCall initial.rip l s q id) := by
  have args : CopyArgs (l.scratch.base+64) (OnPong.addr l (byteView s.mem) q) id.size (identifierCall initial.rip l s q id) :=
    id_args (s := blankState initial.rip l.scratch.base s) initial.rip _ id.size small held.work len
  have sp := congrArg (· - 8#64) (ret.sp.symm.trans post.stack)
  simp only [BitVec.add_sub_cancel] at sp
  exact ⟨args,rfl,sp,ret.pc.symm.trans pc.pc⟩

end Discv5.HandleMessage.X86_64
