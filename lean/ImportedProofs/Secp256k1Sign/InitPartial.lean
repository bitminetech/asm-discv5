import ImportedProofs.Secp256k1Sign.InitProgress

namespace Discv5.Init

open Arm64 (Memory)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild (stateAt StateInput)
open RecordBuild.Change (Same window Ordered Sequence Rows ReadByte encoded_count)
open EntrySet (Entry)
open SetEndpoint (KeyBefore key_before)

set_option maxRecDepth 30000
set_option maxHeartbeats 2800000
attribute [local irreducible] Point.mul nodeId

structure PartialTable (m : Memory) (p : Address) (c : Config) (d : Fn) (xs : List Entry) : Prop where
  order : Ordered ⟨c.seq,xs⟩
  data : StateInput m p ⟨c.seq,xs⟩ c.key
  other : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
    stateAt m p i = (start c d ByteArray.empty).fields i

variable {m n : Memory} {p : Address} {c : Config} {d : Fn} {xs ys ws : List Entry}

theorem partial_table {read : ReadByte}
    (order : Ordered ⟨c.seq,xs⟩)
    (count : m.read64 (p+496) = BitVec.ofNat 64 xs.length)
    (rows : Rows read p xs)
    (kept : ∀ i, 496 ≤ i → i < 2040 → window read p i = stateAt m p i)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
      stateAt m p i = (start c d ByteArray.empty).fields i) :
    PartialTable m p c d xs := by
  have small : xs.length ≤ 16 := order.1.1
  have privateKey : Slice m p 32 (octet c.key.toArray) := by
    intro i hi
    change stateAt m p i = _
    rw [frame i (by omega) (by omega),Node.fields,if_pos hi]
    rfl
  have sequence : Sequence (stateAt m p) c.seq := by
    intro i hi
    rw [frame _ (by omega) (by omega),Node.fields,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    rfl
  refine ⟨order,⟨order.1,privateKey.octets,sequence.word,?_,rows.table_slot order.1 kept⟩,frame⟩
  rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Blank.table (h : Blank (stateAt m p) (start c d ByteArray.empty).fields) :
    PartialTable m p c d [] := by
  apply partial_table (read := m.read8) _ _ _ (fun _ _ _ => rfl) (fun i hi _ => h.1 i hi)
  · exact ⟨⟨by exact Nat.zero_le _,by simp⟩,by exact .nil⟩
  · apply encoded_count
    intro j hj
    rw [h.2 _ (by omega) (by omega)]
    interval_cases j <;> rfl
  · intro i hi
    simp at hi

theorem PartialTable.extend {read : ReadByte} {rc count : Address} (h : PartialTable m p c d xs)
    (order : Ordered ⟨c.seq,ys⟩)
    (update : Update xs ws (stateAt m p) (stateAt n p) rc count)
    (number : count = BitVec.ofNat 64 ys.length)
    (rows : Rows read p ys)
    (kept : ∀ i, 496 ≤ i → i < 2040 → window read p i = stateAt n p i) :
    PartialTable n p c d ys := by
  subst count
  exact partial_table order (encoded_count _ update.encoded) rows kept
    (fun i hi outside => (update.frame i hi outside).trans (h.other i hi outside))

theorem identity_order (c : Config) : Ordered ⟨c.seq,[idEntry]⟩ := by
  refine ⟨⟨by exact (show 1 ≤ EntrySet.capacity by decide),?_⟩,List.pairwise_singleton ..⟩
  intro e he
  have same : e = idEntry := List.mem_singleton.mp he
  subst e
  exact Small.valid ⟨by decide,by decide,by decide⟩

theorem public_order (ok : c.scalar = some d) : Ordered (base c d) := by
  refine ⟨⟨by exact (show 2 ≤ EntrySet.capacity by decide),fun e mem => (base_small ok e mem).valid⟩,?_⟩
  change [idEntry,publicEntry d].Pairwise KeyBefore
  rw [List.pairwise_cons]
  refine ⟨?_,List.pairwise_singleton ..⟩
  simp only [List.mem_singleton,forall_eq]
  rw [key_before]
  change "id".toUTF8.data.toList < "secp256k1".toUTF8.data.toList
  decide +kernel

end Discv5.Init
