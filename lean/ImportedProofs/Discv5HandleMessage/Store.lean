import ImportedProofs.Discv5HandleMessage.Envelope
import Proofs.Discv5BucketARM64Memory
import ImportedProofs.Discv5OnTalkReq.Frame
import ImportedProofs.Discv5OnPong.Domain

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

open Bucket.ARM64 (read64_write64 read64_bytes read64_write64_disjoint write64_outside)
open Zero.ARM64 (Within)
open Copy.ARM64 (readBytes_outside read_written writeBytes_outside)

variable {id : ByteArray} {q : Word}

theorem apart {p : Word} {a b n k : Nat}
    (room : a + n ≤ 2^64) (high : b + k ≤ 2^64)
    (sep : a + n ≤ b ∨ b + k ≤ a) :
    ∀ addr, Within (p + BitVec.ofNat 64 a) n addr →
      ¬ Within (p + BitVec.ofNat 64 b) k addr := by
  rintro addr ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a+i < 2^64 by omega),
    Nat.mod_eq_of_lt (show b+j < 2^64 by omega)] at same
  omega

def clear (l : Layout) (m : Memory) (n : Nat) :=
  (m.write64 (l.scratch.base+72) (BitVec.ofNat 64 n)).write64 (l.scratch.base+64) 0

def store (l : Layout) (m : Memory) (id : ByteArray) :=
  (clear l m id.size).writeBytes (l.scratch.base+64) (nativeBytes id)

theorem store_size (l : Layout) (m : Memory) (small : id.size ≤ 8) :
    ((store l m id).read64 (l.scratch.base+72)).toNat = id.size := by
  have sep := apart (p := l.scratch.base) (a := 72) (b := 64) (n := 8) (k := 8)
    (by decide) (by decide) (by decide)
  have trim : (nativeBytes id).length ≤ 8 := by rw [native_size]; exact small
  have eq : (store l m id).read64 (l.scratch.base+72) =
      (clear l m id.size).read64 (l.scratch.base+72) := by
    rw [read64_bytes,read64_bytes (clear l m id.size)]
    congr 1
    apply readBytes_outside
    rintro a ha ⟨j,hj,rfl⟩
    exact sep _ ha ⟨j,by omega,rfl⟩
  rw [eq,clear,read64_write64_disjoint _ (l.scratch.base+72) (l.scratch.base+64) _ (fun i hi => sep _ ⟨i,hi,rfl⟩),
    read64_write64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem store_data (l : Layout) (m : Memory) (small : id.size ≤ 8) :
    readBytes (store l m id) (l.scratch.base+64) (nativeBytes id).length = nativeBytes id :=
  read_written _ _ _ (by rw [native_size]; omega)

theorem store_outside (small : id.size ≤ 8)
    (outside : ¬ Within (l.scratch.base+64) 16 q) :
    (store l m id).read8 q = m.read8 q := by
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
  have short : ¬ Within (l.scratch.base+64) (nativeBytes id).length q := by
    rw [native_size]
    rintro ⟨j,hj,rfl⟩
    exact lo ⟨j,by omega,rfl⟩
  rw [store,writeBytes_outside _ _ _ _ short,clear,
    write64_outside _ _ _ _ lo,write64_outside _ _ _ _ hi]

theorem stored_talk (l : Layout) (m : Memory) (small : id.size ≤ 8) :
    OnTalkReq.Parsed (store l m id) l (nativeBytes id) :=
  ⟨(store_size l m small).trans (native_size id).symm,store_data l m small⟩

theorem stored_ping {r : OnPing.Request} (l : Layout) (m : Memory)
    (small : id.size ≤ 8) (eq : r.id = nativeBytes id) :
    OnPing.Parsed (store l m id) l r := by
  constructor <;> rw [eq]
  · exact (stored_talk l m small).size
  · exact (stored_talk l m small).bytes

theorem stored_reply (l : Layout) (m : Memory) (full : id.size = 8) :
    OnPong.readId l (store l m id) = id.data.toList := by
  have bytes := store_data l m (id := id) (by omega)
  rw [native_size,full] at bytes
  rw [OnPong.readId,bytes,nativeBytes,List.map_map]
  exact List.map_id _

end Discv5.HandleMessage
