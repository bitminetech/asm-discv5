import ImportedProofs.Discv5HandleMessage.Records
import ImportedProofs.Discv5OnPing.Table
import ImportedProofs.Discv5OnPong.Decoded
import ImportedProofs.Discv5OnFindNode.Decoded
import RlpProofs.Word

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}

def table (xs : List Item) : OnPong.Query := ⟨24,xs⟩

def row (l : Layout) (j : Nat) := recordAddress (OnPong.header l + 24) j

structure Table (l : Layout) (m : Memory) (rs : Array Record) (body : ByteArray) : Prop where
  small : body.size ≤ 1279
  well : WellFormed rs body
  output : ItemsAt m.read8 (OnPong.itemsArea l) 24 rs
  encoded : BytesAt m.read8 l.scratch.base 9408 body

namespace Table

theorem read {offset n : Nat}
    (atWord : WordAt m.read8 (OnPong.itemsArea l).base (24+32*j+offset) n) :
    m.read64 (row l j + BitVec.ofNat 64 offset) = BitVec.ofNat 64 n := by
  have eq : row l j + BitVec.ofNat 64 offset =
      (OnPong.itemsArea l).base + BitVec.ofNat 64 (24+32*j+offset) := by
    change (OnPong.itemsArea l).base + BitVec.ofNat 64 24 +
      BitVec.ofNat 64 (32*j) + BitVec.ofNat 64 offset = _
    rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
  rw [eq,read_word_at atWord]

variable (h : Table l m rs body)
include h

theorem data (hj : j < rs.size) :
    RecordAt m.read8 (OnPong.itemsArea l).base (24+32*j) (recordAt rs j) := by
  rw [recordAt,Array.getElem?_eq_getElem hj,Option.getD_some]
  exact h.output.2 ⟨j,hj⟩

theorem kind (hj : j < rs.size) :
    m.read64 (row l j) = if (recordAt rs j).kind = .bytes then 1 else 2 := by
  have k := read (j := j) (l := l) (m := m) (offset := 0) (h.data hj).1
  cases hk : (recordAt rs j).kind <;> simpa [hk] using k

theorem count (hj : j < rs.size) :
    m.read64 (row l j + 24) = BitVec.ofNat 64 (recordAt rs j).items :=
  read (l := l) (m := m) (j := j) (offset := 24) (h.data hj).2.2.2

theorem capacity : rs.size ≤ 1280 := by
  have fit : 24 + 32 * rs.size ≤ 24 + 32 * 1280 := h.output.1.2.2.2.1
  omega

theorem root (list : (recordAt rs 0).kind = .list) :
    Partition rs 1 rs.size := by
  have shape := (h.well.record 0 h.well.nonempty).2.2
  simpa only [list,h.well.root,Nat.zero_add] using shape

theorem size (list : (recordAt rs 0).kind = .list) :
    (OnPong.shape (table (children rs body 0))).records = rs.size := by
  have width := span h.well 0 h.well.nonempty
  rw [fields h.well.nonempty list,subtreeRecords,children_sum,h.well.root] at width
  exact width

theorem layout (list : (recordAt rs 0).kind = .list) :
    OnPing.Table.Decoded m l ⟨24,children rs body 0⟩ := by
  have len : (OnPing.Table.shape ⟨24,children rs body 0⟩).records = rs.size := h.size list
  have cap : m.read64 (OnPing.Table.header l).base = BitVec.ofNat 64 (24 + 32*1280) := by
    simpa using (read_word_at h.output.1.1.2.2.2)
  refine ⟨⟨?_,?_⟩,read_word_at h.output.1.2.2.2.2.1,by change 24 ≤ 24; decide,by change 24 % 8 = 0; decide,?_,?_,?_,?_,?_,?_⟩
  · rw [len]; exact h.capacity
  · intro n member
    change n ∈ (children rs body 0).map subtreeRecords at member
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp member
    cases x <;> rw [subtreeRecords] <;> omega
  · rw [len,cap]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 32 h.capacity) 24
  · rw [cap]; decide
  · rw [len]; exact read_word_at h.output.1.2.2.2.2.2
  · have value := h.kind h.well.nonempty
    rw [if_neg (by simp [list]),row,recordAddress] at value
    simpa using value
  · rw [len,← h.well.root]; exact h.count h.well.nonempty
  · change EncodedTail _ 1 ((children rs body 0).map subtreeRecords)
    simp only [children,childrenOf,h.well.root,Nat.zero_add]
    exact widths h.well (h.root list) _ (fun _ hj => h.count hj)

end Table
end Discv5.HandleMessage
