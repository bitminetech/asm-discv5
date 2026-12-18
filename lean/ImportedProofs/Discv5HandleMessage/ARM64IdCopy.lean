import ImportedProofs.Discv5HandleMessage.ARM64ClearSlot

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 430000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

private theorem id_keeps (base off : Address) (held : Tagged l tag s) :
    let t := addressState base off s
    Tagged l tag t ∧ t.sp = s.sp := by
  exact ⟨⟨held.work,held.label⟩,rfl⟩

private theorem finish_id {base : Address} (v : l.Valid d) (h : Identifier l m q body id)
    (small : id.size ≤ 8) (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (held : Tagged l tag s)
    (inputs : OnPong.ARM64.CopyArgs (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 62 s))
    (same : SameBytes (clear l m id.size) s.mem l.scratch)
    (live : s.status = .Running)
    (env : CopySpace l code (moveCall base 62 s)) :
    ∃ t xs, Transferred l code (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 62 s) t xs ∧
      Stored l t.mem body id rest ∧
      Retained l s.mem t.mem ∧
      t.pc = sitePC base 62 ∧ t.status = .Running ∧
      Tagged l tag t ∧ t.sp = s.sp := by
  obtain ⟨t,xs,path,after,retain⟩ :=
    transfer_id v h data.small small parsed data root inputs same live env
  have ret := path.2.2.2.1
  obtain ⟨loc,sp,live,saved⟩ := move_back ret
  have work := saved 28 (by decide) (by decide)
  have label := saved 22 (by decide) (by decide)
  exact ⟨t,xs,path,after,retain,loc,live,⟨work.trans held.work,label.trans held.label⟩,sp⟩

theorem copy_id (v : l.Valid d) (h : Identifier l m q body id)
    (small : id.size ≤ 8) (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (held : Tagged l tag s) (ptr : s.readReg64 (.gpr 23) = q) (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)
    (same : SameBytes (clear l m id.size) s.mem l.scratch)
    (off : s.mem.read64 (q+8#64) = OnPong.start m q)
    (entry : SaveEntry initial) (cur : Cursor initial 55 s)
    (read : s.mem.canRead (q+8#64) 8 = true)
    (env : CopySpace l code (moveCall initial.pc 62 (addressState initial.pc (OnPong.start m q) s))) :
    let u := addressState initial.pc (OnPong.start m q) s
    ∃ trace t xs, Replay initial.pc (continuation initial) s trace (moveCall initial.pc 62 u) ∧ trace.length ≤ 8 ∧
      trace = addressTrace initial.pc q ++ [mark initial.pc 61] ∧
      Transferred l code (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall initial.pc 62 u) t xs ∧
      Stored l t.mem body id rest ∧
      Retained l s.mem t.mem ∧
      t.pc = sitePC initial.pc 62 ∧ t.status = .Running ∧
      Tagged l tag t ∧ t.sp = s.sp := by
  let u := addressState initial.pc (OnPong.start m q) s
  obtain ⟨ready,sp⟩ := id_keeps initial.pc (OnPong.start m q) held
  have frame : u.mem = s.mem :=
    (address_args initial.pc (OnPong.start m q) s).2.2.2
  have prior : SameBytes (clear l m id.size) u.mem l.scratch := by
    rw [frame]
    exact same
  obtain ⟨run,pc⟩ := address_run entry cur ptr read off
  have jump := copy_id_jump entry pc
  have inputs := id_args initial.pc (OnPong.start m q) id.size small held.work len
  obtain ⟨t,xs,path,after,retain,loc,live,label,back⟩ := finish_id (s := u)
    v h small parsed data root ready inputs prior pc.live env
  refine ⟨_,t,xs,run.append jump,?_,rfl,path,after,retain,loc,live,label,back.trans sp⟩
  change 7 ≤ 8
  decide

end Discv5.HandleMessage.ARM64
