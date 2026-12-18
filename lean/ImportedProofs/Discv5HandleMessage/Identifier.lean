import ImportedProofs.Discv5HandleMessage.Views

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

variable {id : ByteArray} {d : SendMessage.Input}

def firstField (l : Layout) (xs : List Item) := OnPong.field l (table xs) 0

/-- The payload extent follows from the successful decoder result, including
    for an empty scalar. No input byte is read for a zero-length copy. -/
structure Identifier (l : Layout) (m : Memory) (q : Word) (body id : ByteArray) : Prop where
  kind : m.read64 q = 1#64
  size : OnPong.width m q = BitVec.ofNat 64 id.size
  length : (OnPong.width m q).toNat = id.size
  extent : (OnPong.start m q).toNat + id.size ≤ body.size
  data : readBytes m (OnPong.addr l m q) id.size = nativeBytes id

namespace Table
variable (h : Table l m rs body)
include h

theorem scalar (hj : j < rs.size) (bytes : itemAt rs body j = .bytes id) :
    Identifier l m (row l j) body id := by
  have kind : (recordAt rs j).kind = .bytes := by
    cases hk : (recordAt rs j).kind with
    | bytes => rfl
    | list => rw [fields hj hk] at bytes; contradiction
  obtain ⟨fit,eq⟩ := h.leaf hj kind
  have data := Item.bytes.inj (bytes.symm.trans eq)
  have len : id.size = (recordAt rs j).length := by
    rw [data,ByteArray.size_extract,Nat.min_eq_left fit,Nat.add_sub_cancel_left]
  have size := Table.read (l := l) (m := m) (j := j) (offset := 16) (h.data hj).2.2.1
  have off := Table.read (l := l) (m := m) (j := j) (offset := 8) (h.data hj).2.1
  have bound := h.small
  refine ⟨by simpa [kind] using h.kind hj,?_,?_,?_,?_⟩
  · rw [len]; exact size
  · rw [OnPong.width,size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),len]
  · rw [OnPong.start,off,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),len]
    exact fit
  · rw [OnPong.addr,OnPong.start,off,len,data]
    exact slice h.encoded fit

theorem first (v : l.Valid d) (root : itemAt rs body 0 = .list (x :: xs)) :
    firstField l (x :: xs) ≠ 0#64 ∧ firstField l (x :: xs) = row l 1 ∧
      1 < rs.size ∧ itemAt rs body 1 = x := by
  have hit : (table (x :: xs)).children[(0#64).toNat]? = some x := rfl
  have present := (h.pong root).field_nonzero v hit
  exact ⟨present,OnPong.field_hit l hit,locate_first h.well root (k := 0) rfl⟩

theorem root_words :
    m.read64 (OnPong.header l + 8#64) = 24#64 ∧
    m.read64 (row l 0) = match itemAt rs body 0 with
      | .bytes _ => 1#64
      | .list _ => 2#64 := by
  refine ⟨read_word_at h.output.1.2.2.2.2.1,?_⟩
  rw [h.kind h.well.nonempty]
  cases hk : (recordAt rs 0).kind with
  | list => rw [fields h.well.nonempty hk]; rfl
  | bytes => rw [(h.leaf h.well.nonempty hk).2]; rfl

end Table
end Discv5.HandleMessage
