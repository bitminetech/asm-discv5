import ImportedProofs.Discv5HandleMessage.X86_64ReadRoot

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop} {g : Copy.X86_64.Grants}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

theorem write_id (v : l.Valid d) (held : Tagged l tag s)
    (h : Identifier l (byteView s.mem) q body id) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l (byteView s.mem) rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.regs.r14 = q) (len : s.regs.rbp = BitVec.ofNat 64 id.size)
    (entry : SaveEntry initial) (cur : Cursor initial 44 s)
    (freeLength : CodeFree initial (l.scratch.base+72#64)) (freeId : CodeFree initial (l.scratch.base+64#64))
    (valid : canonical (childPC initial.rip .copy) = true)
    (sep : ∀ j < 8, ¬l.scratch.Contains ((blankState initial.rip l.scratch.base s).regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l ((blankState initial.rip l.scratch.base s).regs.rsp-8#64+BitVec.ofNat 64 j))
    (env : CopySpace g l code (moveCall initial.rip 51 (addressState initial.rip (OnPong.start (byteView s.mem) q) (blankState initial.rip l.scratch.base s)))) :
    let b := blankState initial.rip l.scratch.base s
    let u := addressState initial.rip (OnPong.start (byteView s.mem) q) b
    ∃ trace t xs, Replay initial.rip (continuation initial) s trace (moveCall initial.rip 51 u) ∧ trace.length ≤ 10 ∧
      trace = blankTrace initial.rip l.scratch.base ++
        (addressTrace initial.rip q ++ [⟨sitePC initial.rip 50,5,none,some (s.regs.rsp-8,8)⟩]) ∧
      Transferred g l code (l.scratch.base+64) (OnPong.addr l (byteView s.mem) q) id.size (moveCall initial.rip 51 u) t xs ∧
      Stored l (byteView t.mem) body id rest ∧
      Retained l (byteView s.mem) (byteView t.mem) ∧
      t.rip = sitePC initial.rip 51 ∧ t.ms = none ∧
      Tagged l tag t ∧ t.regs.rsp = s.regs.rsp := by
  let b := blankState initial.rip l.scratch.base s
  obtain ⟨run,atAddress,same,keep,off,ready,ptr',len',sp⟩ :=
    clear_slot v held data root field ptr len entry cur freeLength freeId
  obtain ⟨trace,t,xs,call,bound,exactTrace,path,stored,retain,loc,live,tagged,back⟩ :=
    copy_id (s := b) v h small parsed data root ready ptr' len' same off
      entry atAddress valid sep outside env
  refine ⟨_,t,xs,run.append call,?_,?_,path,stored,keep.trans retain,loc,live,tagged,back.trans sp⟩
  · rw [List.length_append]
    change 2 + trace.length ≤ 10
    omega
  · rw [exactTrace,sp]

end Discv5.HandleMessage.X86_64
