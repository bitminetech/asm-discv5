import ImportedProofs.Discv5HandleMessage.SourceFacts
import ImportedProofs.Discv5HandleMessage.ARM64Recovery

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {outcome : Decision} {fields : List Item} {rs : Array Record}

open OnPong.ARM64 (CopyArgs Returned)

structure Issued (initial : State) (payload : Bool) (dst src : Word) (n : Nat) (s : State) : Prop where
  args : CopyArgs dst src n s
  pc : s.pc = (childPC initial.pc .copy)
  sp : s.sp = (stack initial).base
  back : Copy.ARM64.continuation s = sitePC initial.pc (if payload then 28 else 62)

structure Queried (initial : State) (l : Layout) (fields : List Item) (s : State) : Prop where
  args : FieldArgs l (table fields) 0 s
  pc : s.pc = (childPC initial.pc .msg_field)
  back : Discv5.Requirements.MsgField.ARM64.link s = sitePC initial.pc 45

theorem queried (here : Station l code initial s) (o : Origin l code d initial plaintext offset)
    (pc : Cursor initial 42 s) (held : Tagged l tag s)
    (data : Table l s.mem rs body) (root : itemAt rs body 0 = .list fields) :
    Queried initial l fields (lookupState initial.pc s) := by
  have align : s.sp.toNat % 16 = 0 := by rw [here.stack]; exact o.aligned
  exact ⟨lookup_args initial.pc pc.live align held.work data root,rfl,rfl⟩

theorem payload_issued (post : Station l code initial t)
    (pc : Cursor initial 28 t)
    (ret : Returned (payloadCall initial.pc l s body offset tag) t)
    (work : s.readReg64 (.gpr 0) = l.scratch.base) (small : body.size ≤ 1279) :
    Issued initial true ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall initial.pc l s body offset tag) := by
  have inputs := begin_body (s := s) (l := l) initial.pc body.size offset tag work
  have args : CopyArgs ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall initial.pc l s body offset tag) :=
    body_args (body := body) initial.pc small inputs.out inputs.src inputs.count
  exact ⟨args,rfl,ret.sp.symm.trans post.stack,ret.pc.symm.trans pc.pc⟩

theorem identifier_issued {q : Word} (post : Station l code initial t)
    (pc : Cursor initial 62 t)
    (ret : Returned (identifierCall initial.pc l s q id) t)
    (held : Tagged l tag s) (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)
    (small : id.size ≤ 8) :
    Issued initial false (l.scratch.base+64) (OnPong.addr l s.mem q) id.size (identifierCall initial.pc l s q id) := by
  have args : CopyArgs (l.scratch.base+64) (OnPong.addr l s.mem q) id.size (identifierCall initial.pc l s q id) :=
    id_args (s := blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s) initial.pc _ id.size small held.work len
  exact ⟨args,rfl,ret.sp.symm.trans post.stack,ret.pc.symm.trans pc.pc⟩

end Discv5.HandleMessage.ARM64
