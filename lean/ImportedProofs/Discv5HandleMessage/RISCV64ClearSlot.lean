import ImportedProofs.Discv5HandleMessage.FieldOffset
import ImportedProofs.Discv5HandleMessage.RISCV64BodyCopy

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 380000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

theorem clear_slot (v : l.Valid d) (h : Tagged l tag s)
    (data : Table l (ramView p s) rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.regs.get? .x21 = some (q)) (len : s.regs.get? .x18 = some (BitVec.ofNat 64 id.size))
    (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 65))
    (length : CanStore p s base 65 (l.scratch.base+72#64))
    (after : RegionReady p (setLengthState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base stop)
    (blank : CanStore p (setLengthState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base 66 (l.scratch.base+64#64))
    (unique : Reply.RISCV64.Unique p l code)
    (high : OnPong.RISCV64.Contiguous p (l.scratch.base+72#64))
    (low : OnPong.RISCV64.Contiguous p (l.scratch.base+64#64)) :
    let u := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
    BodyReplay base stop s (blankTrace base l.scratch.base) u ∧
      u.regs.get? .PC = some (sitePC base 67) ∧
      SameBytes (clear l (ramView p s) id.size) (ramView p u) l.scratch ∧
      Retained l (ramView p s) (ramView p u) ∧
      (ramView p u).read64 (q+8#64) = OnPong.start (ramView p s) q ∧
      Tagged l tag u ∧ u.regs.get? .x21 = some (q) ∧ u.regs.get? .x18 = some (BitVec.ofNat 64 id.size) ∧
      u.regs.get? .x2 = s.regs.get? .x2 := by
  let u := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
  have prior := SameBytes.refl (ramView p s) v.scratch.1
  obtain ⟨run,_,atCall⟩ := blank_run region cur h.work len length after blank
  have same := blank_agrees (s := s) (base := base) (n := id.size) prior
    (word_map unique high (id_count v).inside) (word_map unique low (id_base v).inside)
  have keep := blank_hold (s := s) (base := base) v unique (BitVec.ofNat 64 id.size) high low
  have off := field_offset v data root same
  rw [← field] at off
  refine ⟨run,atCall,same,keep,off,⟨?_,?_⟩,?_,?_,?_⟩ <;>
    simp (disch := decide) only [blank_gpr,h.work,h.label,ptr,len]

end Discv5.HandleMessage.RISCV64
