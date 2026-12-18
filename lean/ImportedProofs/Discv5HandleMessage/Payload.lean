import ImportedProofs.Discv5HandleMessage.Table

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

theorem get_read (p : Word) (n i : Nat) (fit : i < n) :
    (readBytes m p n)[i]'(by rw [readBytes_length]; exact fit) =
      m.read8 (p + BitVec.ofNat 64 i) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (m.read8 p :: readBytes m (p + 1#64) n)[i + 1]'_ = _
      rw [List.getElem_cons_succ,ih (p + 1#64) i (by omega),BitVec.ofNat_add]
      congr 1
      ac_rfl

theorem native_size (b : ByteArray) : (nativeBytes b).length = b.size := by
  rw [nativeBytes,List.length_map,Array.length_toList]; rfl

theorem slice {offset len : Nat} (atBody : BytesAt m.read8 l.scratch.base 9408 body)
    (fits : offset + len ≤ body.size) :
    readBytes m (l.scratch.base+9408#64+BitVec.ofNat 64 offset) len =
      nativeBytes (body.extract offset (offset+len)) := by
  have size : (body.extract offset (offset+len)).size = len := by
    rw [ByteArray.size_extract,Nat.min_eq_left fits,Nat.add_sub_cancel_left]
  apply List.ext_getElem
  · rw [readBytes_length,native_size,size]
  · intro i a _
    have hi : i < len := by rwa [readBytes_length] at a
    have hb : i < (body.extract offset (offset+len)).size := by rwa [size]
    rw [get_read _ _ i hi]
    simp only [nativeBytes,List.getElem_map,Array.getElem_toList]
    have cell := atBody ⟨offset+i,by omega⟩
    have addr : l.scratch.base + 9408#64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i =
        l.scratch.base + BitVec.ofNat 64 (9408+(offset+i)) := by
      rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
    rw [addr]
    exact cell.trans (congrArg UInt8.toBitVec (ByteArray.getElem_extract hb)).symm

namespace Table
variable (h : Table l m rs body)
include h

theorem leaf (hj : j < rs.size) (kind : (recordAt rs j).kind = .bytes) :
    (recordAt rs j).offset + (recordAt rs j).length ≤ body.size ∧
    itemAt rs body j = .bytes
      (body.extract (recordAt rs j).offset ((recordAt rs j).offset + (recordAt rs j).length)) := by
  have shape := (h.well.record j hj).2.2
  simp only [kind] at shape
  exact ⟨shape.2,by rw [itemAt.eq_def,dif_pos hj]; simp [kind]⟩

theorem describe (hj : j < rs.size) :
    (OnPong.describe (itemAt rs body j)).payload.length ≤ 1280 ∧
      OnPong.Describes l m (row l j) (itemAt rs body j) := by
  have tag := h.kind hj
  cases hk : (recordAt rs j).kind with
  | list =>
    rw [fields hj hk]
    simp only [hk,reduceCtorEq,if_false] at tag
    exact ⟨by change 0 ≤ 1280; decide,tag,fun e => by rw [tag] at e; contradiction,
      fun a => by have := a.1; rw [tag] at this; contradiction,
      fun a => by have := a.1; rw [tag] at this; contradiction⟩
  | bytes =>
    obtain ⟨fits,r⟩ := h.leaf hj hk
    have bound := h.small
    have size := Table.read (l := l) (m := m) (j := j) (offset := 16) (h.data hj).2.2.1
    have off := Table.read (l := l) (m := m) (j := j) (offset := 8) (h.data hj).2.1
    rw [r]
    simp only [OnPong.describe,native_size,ByteArray.size_extract,Nat.min_eq_left fits,
      Nat.add_sub_cancel_left]
    have sz : (OnPong.width m (row l j)).toNat = (recordAt rs j).length := by
      rw [OnPong.width,size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega,by simpa [hk] using tag,fun _ => by
      rw [OnPong.describe,native_size,ByteArray.size_extract,Nat.min_eq_left fits,Nat.add_sub_cancel_left]
      exact size,fun _ => ?_,fun _ => ?_⟩
    · rw [sz,OnPong.start,off,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [OnPong.payload,sz,OnPong.addr,OnPong.start,off]
      exact slice h.encoded fits

end Table
end Discv5.HandleMessage
