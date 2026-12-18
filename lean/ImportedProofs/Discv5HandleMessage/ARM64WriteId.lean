import ImportedProofs.Discv5HandleMessage.ARM64ReadRoot

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

theorem write_id (v : l.Valid d) (held : Tagged l tag s)
    (h : Identifier l s.mem q body id) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l s.mem rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.readReg64 (.gpr 23) = q) (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)
    (entry : SaveEntry initial) (cur : Cursor initial 53 s)
    (length : s.mem.canWrite (l.scratch.base+72#64) 8 = true)
    (blank : (s.mem.write64 (l.scratch.base+72#64) (BitVec.ofNat 64 id.size)).canWrite (l.scratch.base+64#64) 8 = true)
    (freeLength : CodeFree initial (l.scratch.base+72#64)) (freeId : CodeFree initial (l.scratch.base+64#64))
    (read : (blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s).mem.canRead (q+8#64) 8 = true)
    (env : CopySpace l code (moveCall initial.pc 62 (addressState initial.pc (OnPong.start s.mem q) (blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s)))) :
    let b := blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s
    let u := addressState initial.pc (OnPong.start s.mem q) b
    ∃ trace t xs, Replay initial.pc (continuation initial) s trace (moveCall initial.pc 62 u) ∧ trace.length ≤ 10 ∧
      trace = blankTrace initial.pc l.scratch.base ++
        (addressTrace initial.pc q ++ [mark initial.pc 61]) ∧
      Transferred l code (l.scratch.base+64) (OnPong.addr l s.mem q) id.size (moveCall initial.pc 62 u) t xs ∧
      Stored l t.mem body id rest ∧
      Retained l s.mem t.mem ∧
      t.pc = sitePC initial.pc 62 ∧ t.status = .Running ∧
      Tagged l tag t ∧ t.sp = s.sp := by
  let b := blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s
  obtain ⟨run,atAddress,same,keep,off,ready,ptr',len',sp⟩ :=
    clear_slot v held data root field ptr len entry cur length blank freeLength freeId
  obtain ⟨trace,t,xs,call,bound,exactTrace,path,stored,retain,loc,live,tagged,back⟩ :=
    copy_id (s := b) v h small parsed data root ready ptr' len' same off
      entry atAddress read env
  refine ⟨_,t,xs,run.append call,?_,?_,path,stored,keep.trans retain,loc,live,tagged,back.trans sp⟩
  · rw [List.length_append]
    change 2 + trace.length ≤ 10
    omega
  · rw [exactTrace]

end Discv5.HandleMessage.ARM64
