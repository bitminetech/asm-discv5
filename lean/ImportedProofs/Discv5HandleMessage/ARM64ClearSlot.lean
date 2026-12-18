import ImportedProofs.Discv5HandleMessage.FieldOffset
import ImportedProofs.Discv5HandleMessage.ARM64BodyCopy

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 380000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

theorem clear_slot (v : l.Valid d) (h : Tagged l tag s)
    (data : Table l s.mem rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.readReg64 (.gpr 23) = q) (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)
    (entry : SaveEntry initial) (cur : Cursor initial 53 s)
    (length : s.mem.canWrite (l.scratch.base+72#64) 8 = true)
    (blank : (s.mem.write64 (l.scratch.base+72#64) (BitVec.ofNat 64 id.size)).canWrite (l.scratch.base+64#64) 8 = true)
    (freeLength : CodeFree initial (l.scratch.base+72#64)) (freeId : CodeFree initial (l.scratch.base+64#64)) :
    let u := blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s
    Replay initial.pc (continuation initial) s (blankTrace initial.pc l.scratch.base) u ∧
      Cursor initial 55 u ∧
      SameBytes (clear l s.mem id.size) u.mem l.scratch ∧
      Retained l s.mem u.mem ∧
      u.mem.read64 (q+8#64) = OnPong.start s.mem q ∧
      Tagged l tag u ∧ u.readReg64 (.gpr 23) = q ∧ u.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size ∧
      u.sp = s.sp := by
  let u := blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s
  have prior := SameBytes.refl s.mem v.scratch.1
  obtain ⟨run,atCall⟩ := blank_run entry cur h.work len length blank freeLength freeId
  have same := blank_agrees (s := s) (n := id.size) initial.pc prior
  have keep := blank_hold (base := initial.pc) (s := s) v (BitVec.ofNat 64 id.size)
  have off := field_offset v data root same
  rw [← field] at off
  exact ⟨run,atCall,same,keep,off,⟨h.work,h.label⟩,ptr,len,rfl⟩

end Discv5.HandleMessage.ARM64
