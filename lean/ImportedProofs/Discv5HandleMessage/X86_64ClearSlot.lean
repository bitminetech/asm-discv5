import ImportedProofs.Discv5HandleMessage.FieldOffset
import ImportedProofs.Discv5HandleMessage.X86_64BodyCopy

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 380000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop} {g : Copy.X86_64.Grants}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

theorem clear_slot (v : l.Valid d) (h : Tagged l tag s)
    (data : Table l (byteView s.mem) rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.regs.r14 = q) (len : s.regs.rbp = BitVec.ofNat 64 id.size)
    (entry : SaveEntry initial) (cur : Cursor initial 44 s)
    (freeLength : CodeFree initial (l.scratch.base+72#64)) (freeId : CodeFree initial (l.scratch.base+64#64)) :
    let u := blankState initial.rip l.scratch.base s
    Replay initial.rip (continuation initial) s (blankTrace initial.rip l.scratch.base) u ∧
      Cursor initial 46 u ∧
      SameBytes (clear l (byteView s.mem) id.size) (byteView u.mem) l.scratch ∧
      Retained l (byteView s.mem) (byteView u.mem) ∧
      (byteView u.mem).read64 (q+8#64) = OnPong.start (byteView s.mem) q ∧
      Tagged l tag u ∧ u.regs.r14 = q ∧ u.regs.rbp = BitVec.ofNat 64 id.size ∧
      u.regs.rsp = s.regs.rsp := by
  let u := blankState initial.rip l.scratch.base s
  have prior := SameBytes.refl (byteView s.mem) v.scratch.1
  obtain ⟨run,atCall⟩ := blank_run entry cur h.work freeLength freeId
  have same := blank_agrees (s := s) (n := id.size) initial.rip prior len
  have keep := blank_hold (base := initial.rip) v s
  have off := field_offset v data root same
  rw [← field] at off
  exact ⟨run,atCall,same,keep,off,⟨h.work,h.label⟩,ptr,len,rfl⟩

end Discv5.HandleMessage.X86_64
