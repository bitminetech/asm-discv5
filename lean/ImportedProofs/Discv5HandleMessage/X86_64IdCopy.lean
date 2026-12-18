import ImportedProofs.Discv5HandleMessage.X86_64ClearSlot

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 430000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop} {g : Copy.X86_64.Grants}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

private theorem id_regs (s : Cpu) (pc1 pc2 pc3 pc4 off dx dy : Address) :
    let u := movePC s .rdi (s.regs.r15 + dx) pc1
    let w := movePC u .rsi off pc2
    let z := movePC w .rsi (w.regs.r15 + w.regs.rsi + dy) pc3
    let t := movePC z .rdx z.regs.rbp pc4
    t.regs.r15 = s.regs.r15 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.rsp = s.regs.rsp :=
  ⟨rfl,rfl,rfl⟩

private theorem id_keeps (base off : Address) (held : Tagged l tag s) :
    let t := addressState base off s
    Tagged l tag t ∧ t.regs.rsp = s.regs.rsp := by
  obtain ⟨a,b,c⟩ := id_regs s (sitePC base 47) (sitePC base 48)
    (sitePC base 49) (sitePC base 50) off 64 9408
  exact ⟨⟨a.trans held.work,b.trans held.label⟩,c⟩

private theorem finish_id {base : Address} (v : l.Valid d) (h : Identifier l m q body id)
    (small : id.size ≤ 8) (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (held : Tagged l tag s)
    (inputs : OnPong.X86_64.CopyArgs (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 51 s))
    (same : SameBytes (clear l m id.size) (byteView s.mem) l.scratch)
    (live : s.ms = none)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (env : CopySpace g l code (moveCall base 51 s)) :
    ∃ t xs, Transferred g l code (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 51 s) t xs ∧
      Stored l (byteView t.mem) body id rest ∧
      Retained l (byteView s.mem) (byteView t.mem) ∧
      t.rip = sitePC base 51 ∧ t.ms = none ∧
      Tagged l tag t ∧ t.regs.rsp = s.regs.rsp := by
  have placed := move_preserves base 51 same sep
  have stack := hold_link v s.mem _ (sitePC base 51) outside
  obtain ⟨t,xs,path,after,retain⟩ :=
    transfer_id v h data.small small parsed data root inputs placed live env
  have ret := path.2.2.2.1
  obtain ⟨loc,sp,live,saved⟩ := move_back ret
  obtain ⟨_,_,_,label,_,work⟩ := saved
  exact ⟨t,xs,path,after,stack.trans retain,loc,live,⟨work.trans held.work,label.trans held.label⟩,sp⟩

theorem copy_id (v : l.Valid d) (h : Identifier l m q body id)
    (small : id.size ≤ 8) (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (held : Tagged l tag s) (ptr : s.regs.r14 = q) (len : s.regs.rbp = BitVec.ofNat 64 id.size)
    (same : SameBytes (clear l m id.size) (byteView s.mem) l.scratch)
    (off : (byteView s.mem).read64 (q+8#64) = OnPong.start m q)
    (entry : SaveEntry initial) (cur : Cursor initial 46 s)
    (valid : canonical (childPC initial.rip .copy) = true)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (env : CopySpace g l code (moveCall initial.rip 51 (addressState initial.rip (OnPong.start m q) s))) :
    let u := addressState initial.rip (OnPong.start m q) s
    ∃ trace t xs, Replay initial.rip (continuation initial) s trace (moveCall initial.rip 51 u) ∧ trace.length ≤ 8 ∧
      trace = addressTrace initial.rip q ++ [⟨sitePC initial.rip 50,5,none,some (s.regs.rsp-8,8)⟩] ∧
      Transferred g l code (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall initial.rip 51 u) t xs ∧
      Stored l (byteView t.mem) body id rest ∧
      Retained l (byteView s.mem) (byteView t.mem) ∧
      t.rip = sitePC initial.rip 51 ∧ t.ms = none ∧
      Tagged l tag t ∧ t.regs.rsp = s.regs.rsp := by
  let u := addressState initial.rip (OnPong.start m q) s
  obtain ⟨ready,sp⟩ := id_keeps initial.rip (OnPong.start m q) held
  have frame : u.mem = s.mem :=
    (address_args initial.rip (OnPong.start m q) s).2.2.2
  have prior : SameBytes (clear l m id.size) (byteView u.mem) l.scratch := by
    rw [frame]
    exact same
  obtain ⟨run,pc⟩ := address_run entry cur ptr off
  have jump := copy_id_jump entry pc valid
  have inputs := id_args initial.rip (OnPong.start m q) id.size small held.work len
  rw [← sp] at sep outside
  obtain ⟨t,xs,path,after,retain,loc,live,label,back⟩ := finish_id (s := u)
    v h small parsed data root ready inputs prior pc.live sep outside env
  refine ⟨_,t,xs,run.append jump,?_,by rw [sp],path,after,retain,loc,live,label,back.trans sp⟩
  change 5 ≤ 8
  decide

end Discv5.HandleMessage.X86_64
