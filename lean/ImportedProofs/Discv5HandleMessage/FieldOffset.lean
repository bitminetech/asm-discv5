import ImportedProofs.Discv5HandleMessage.Stored

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}


open PacketEncode (SameBytes)
open Zero.ARM64 (Within)
open Bucket.ARM64 (write64_outside)
variable {d : SendMessage.Input} {t : Memory} {n : Nat} {q : Word}

private theorem clear_outside (outside : ¬ Within (l.scratch.base+64) 16 q) :
    (clear l m n).read8 q = m.read8 q := by
  have lo : ¬ Within (l.scratch.base+64) 8 q := by
    rintro ⟨j,hj,rfl⟩
    exact outside ⟨j,by omega,rfl⟩
  have hi : ¬ Within (l.scratch.base+72) 8 q := by
    rintro ⟨j,hj,rfl⟩
    apply outside
    refine ⟨8+j,by omega,?_⟩
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    change _ + _ = _ + _
    rw [BitVec.add_assoc (l.scratch.base) 64 8#64]
    rfl
  unfold Memory.read8
  rw [clear,write64_outside _ _ _ _ lo,write64_outside _ _ _ _ hi]

theorem field_offset (v : l.Valid d) (data : Table l m rs body)
    (root : itemAt rs body 0 = .list (x :: xs))
    (same : SameBytes (clear l m n) t l.scratch) :
    t.read64 (firstField l (x :: xs)+8#64) = OnPong.start m (firstField l (x :: xs)) := by
  obtain ⟨_,field,index,_⟩ := data.first v root
  have after : Table l (clear l m n) rs body :=
    data.keep (preserved_of_frame fun _ hit => clear_outside hit)
  have seen := after.keep (scratch_preserved same v)
  rw [field]
  exact (Table.read (l := l) (m := t) (j := 1) (offset := 8) (seen.data index).2.1).trans
    (Table.read (l := l) (m := m) (j := 1) (offset := 8) (data.data index).2.1).symm

end Discv5.HandleMessage
